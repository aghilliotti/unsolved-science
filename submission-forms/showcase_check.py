"""Validate the optional deterministic showcase update for a single contribution."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

SHOWCASE = "web/data/verified.json"
SHOWCASE_TEST = "tests/test_verified_showcase.py"


def run(cwd, *args):
    result = subprocess.run(args, cwd=cwd, capture_output=True, text=True, check=False)
    if result.returncode:
        raise RuntimeError(f"{' '.join(args)} failed:\n{result.stdout}{result.stderr}")
    return result.stdout.strip()


def validate_scope(submission, changes):
    """Count the feed separately and disallow any other extra or modified file."""
    path = Path(submission)
    prefix = (path.parent / "artifacts" / path.stem).as_posix() + "/"
    if changes.get(submission) != "added":
        raise ValueError(f"The contribution must add {submission}")
    for name, status in changes.items():
        if name == SHOWCASE and status == "modified":
            continue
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
    """Replay the merge and require the committed feed to match regeneration exactly."""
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
            path = worktree / SHOWCASE
            committed = path.read_bytes() if path.exists() else None
            generated = generate_showcase(worktree, main, submission)
            actual = path.read_bytes() if path.exists() else None
            if committed != actual or generated != (SHOWCASE in changes):
                raise ValueError("The merged showcase feed differs from exact repository regeneration")
        finally:
            run(repo, "git", "worktree", "remove", "--force", str(worktree))
