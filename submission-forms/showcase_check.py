"""Validate one submission’s paths and replay repository checks."""
from functools import lru_cache
import json
from pathlib import Path
import subprocess
import sys
import tempfile

SHOWCASE = "web/data/verified.json"
SHOWCASE_TEST = "tests/test_verified_showcase.py"
BASE_TESTS = {
    SHOWCASE_TEST: "showcase_test",
    "tests/test_zenodo_publish.py": "zenodo_packaging_test",
    "tests/test_doi_registry.py": "doi_registry_test",
    "tests/test_mathlib_prep.py": "mathlib_prep_test",
    "tests/test_empirical_track.py": "empirical_track_test",
    "tests/test_model_benchmark.py": "model_benchmark_test",
}


def run(cwd, *args):
    result = subprocess.run(args, cwd=cwd, capture_output=True, text=True, check=False)
    if result.returncode:
        raise RuntimeError(f"{' '.join(args)} failed:\n{result.stdout}{result.stderr}")
    return result.stdout.strip()


@lru_cache(maxsize=32)
def base_test_paths(repo, base):
    """Find the applicable test paths in the exact upstream snapshot."""
    return run(repo, "git", "ls-tree", "-r", "--name-only", base, "--", *BASE_TESTS).splitlines()


def complete_base_receipt(repo, base, head, files, audit):
    """Require every locally replayed check applicable to the tested base."""
    if (
        audit.get("status") != "passed"
        or audit.get("head") != head
        or audit.get("base") != base
        or audit.get("files") != sorted(files)
        or audit.get("submission_files_only") is not True
    ):
        return False
    tests = base_test_paths(repo, base)
    if not all(audit.get(BASE_TESTS[path]) == "passed" for path in tests):
        return False
    return "tests/test_doi_registry.py" not in tests or audit.get("community_rebuild") == "passed"


def validate_scope(submission, changes):
    """Allow additions to one submission record and its own artifact directory."""
    path = Path(submission)
    prefix = (path.parent / "artifacts" / path.stem).as_posix() + "/"
    if changes.get(submission) != "added":
        raise ValueError(f"The contribution must add {submission}")
    for name, status in changes.items():
        if status != "added" or (name != submission and not name.startswith(prefix)):
            raise ValueError(f"Unexpected change: {status} {name}")


def feed_entries(text):
    rows = json.loads(text)["entries"]
    result = {entry["submission_path"]: entry for entry in rows}
    if len(rows) != len(result):
        raise ValueError("Duplicate submission paths in the verified showcase")
    return result


def generate_showcase(worktree, base, submission):
    """Run the repository writer and permit only the submitted entry in the delta."""
    if not (worktree / SHOWCASE_TEST).is_file():
        if (worktree / SHOWCASE).exists():
            raise ValueError("Showcase feed exists but its repository test is missing")
        return False
    before = subprocess.check_output(["git", "show", f"{base}:{SHOWCASE}"], cwd=worktree)
    run(worktree, sys.executable, "scripts/build_community.py", "--verified-only")
    after = (worktree / SHOWCASE).read_bytes()
    changed = before != after
    if changed:
        prior = feed_entries(before)
        result = feed_entries(after)
        if (
            set(result) - set(prior) != {submission}
            or any(result.get(path) != entry for path, entry in prior.items())
        ):
            raise ValueError("Showcase regeneration includes changes outside the submitted entry")
    run(worktree, sys.executable, "scripts/validate_problems.py")
    run(worktree, sys.executable, SHOWCASE_TEST)
    return changed


def verify_current_main(repo, main, head, submission, files):
    """Replay the merge and check the unchanged committed showcase snapshot."""
    with tempfile.TemporaryDirectory(prefix="review-submission-main-") as tmp:
        worktree = Path(tmp) / "review"
        run(repo, "git", "worktree", "add", "--quiet", "--detach", str(worktree), main)
        try:
            run(worktree, "git", "merge", "--quiet", "--no-commit", "--no-ff", head)
            raw_changes = run(worktree, "git", "diff", "--no-renames", "--name-status", main)
            statuses = {"A": "added", "M": "modified"}
            changes = {}
            for line in raw_changes.splitlines():
                status, name = line.split("\t", 1)
                changes[name] = statuses.get(status, status)
            validate_scope(submission, changes)
            if set(changes) != set(files):
                raise ValueError("Current-main merge changes differ from the manifest")
            run(worktree, sys.executable, "scripts/verify_submissions.py", submission)
            run(worktree, sys.executable, "scripts/validate_problems.py")
            for test in BASE_TESTS:
                if (worktree / test).is_file():
                    run(worktree, sys.executable, test)
            if (worktree / "tests/test_doi_registry.py").is_file():
                run(worktree, sys.executable, "scripts/build_community.py", "--strict")
        finally:
            run(repo, "git", "worktree", "remove", "--force", str(worktree))
