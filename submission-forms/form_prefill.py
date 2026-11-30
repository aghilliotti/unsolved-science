"""Render plain GitHub pull request forms and their short-link fallbacks."""
from pathlib import Path
import re
from urllib.parse import parse_qs, urlencode, urlsplit

from showcase_check import SHOWCASE

UPSTREAM = "Okidoki9903/unsolved-science"
FORK = "aghilliotti/unsolved-science"
FORK_OWNER, FORK_REPOSITORY = FORK.split("/")
SOLUTIONS = {"solution", "milestone"}
MAX_PRIMARY_URL = 1900
NO_VERIFIER_LINE = "- No registered verifier. Manual statement review."

CHECK_SECTION = {
    "solution": "Solution / milestone",
    "milestone": "Solution / milestone",
    "spec_audit": "Spec audit",
    "reduction": "Reduction",
    "dead_end": "Dead end",
}


def checklist_items(template):
    """Read the applicable checkboxes from the current upstream template."""
    sections = {}
    section = None
    for line in template.splitlines():
        heading = re.fullmatch(r"#{2,3} (.+)", line)
        if heading:
            section = heading[1]
        elif section and line.startswith("- [ ] "):
            sections.setdefault(section, []).append(line[6:])
    return sections


def reproduction_note(notes, problem, submission, files):
    """Keep documented replay commands and add a compiling Lean check when needed."""
    lean_commands = re.compile(r"\bpython3?\s+tools/lean_check\.py\b([^`\n]*)")
    other_notes = lean_commands.sub("", notes)
    runnable = re.search(r"\b(?:python3?|g\+\+|lake env lean|lean --run)\s+\S+", other_notes)
    scripts = [Path(name).name for name in files if name.endswith("/verify.py") or
               re.search(r"/verify_[a-z0-9_]+\.py$", name)]
    args = {"FORM-20457": " --verify", "FORM-21039": " --verify-to 7"}.get(problem, "")
    lean_files = {name for name in files if name.endswith(".lean")}
    commands = []
    if not runnable and scripts:
        commands.append(f"From the artifact directory run `python3 {scripts[0]}{args}`.")
    elif not runnable and any(name.endswith("/transfer.py") for name in files):
        commands.append("From the artifact directory run `python3 transfer.py --verify`.")

    covered_lean = set()
    non_compiling = {"--static-only", "--audit-only", "--expect-fail", "--plan"}
    for invocation in lean_commands.finditer(notes):
        options = invocation[1].split()
        option_names = {option.partition("=")[0] for option in options}
        if "--require-compile" not in options or non_compiling.intersection(option_names):
            continue
        if "--all" in options or re.search(r"(?:^|\s)--changed(?:=|\s+)origin/main(?:\s|$)", invocation[1]):
            covered_lean.update(lean_files)
        covered_lean.update(lean_files.intersection(option.removeprefix("./") for option in options))
    unchecked_lean = lean_files - covered_lean
    if unchecked_lean:
        target = min(unchecked_lean) if len(unchecked_lean) == 1 else "--changed origin/main"
        commands.append(f"From the repo root run `python3 tools/lean_check.py --require-compile {target}`.")

    if not lean_files and not commands and not runnable:
        commands.append(f"For the repository record, run `python3 tools/unsolved.py check {submission}` from the repo root.")
    return " ".join(filter(None, (*commands, notes)))


def render_form(template, path, entry, report, notes, reviewed_source, *, files=(), summary=None):
    """Keep all applicable upstream checks in a compact, truthful PR description."""
    kind = entry["contribution_type"]
    problem = entry["problem_id"]
    if kind == "milestone":
        problem += f" / {entry['milestone_id']}"
    submission = Path(path).as_posix()
    prefix = (Path(submission).parent / "artifacts").as_posix() + "/"
    artifacts = [file for file in files if file not in {submission, SHOWCASE}]
    verified = bool(report["ok"])
    sections = checklist_items(template)
    if len(sections.get("Checklist (all PRs)", ())) not in {5, 6} or CHECK_SECTION[kind] not in sections:
        raise ValueError("Unrecognized upstream PR template")

    models = ", ".join(short_model(name) for name in entry["models_or_engines"])
    common = (
        (verified, "Submission layout follows repository rules."),
        (verified, "Local CLI and PR-diff checks passed."),
        (True, "Public handle only."),
        (verified and all(file.startswith(prefix) for file in artifacts),
         "Artifacts stay in the problem folder."),
        (reviewed_source, "Problem brief and known dead ends reviewed."),
        (verified, "Verifiers, tools, scripts, schemas and workflows unchanged."),
    )
    special = {
        "solution": ("Solves the named source question.",),
        "milestone": ("Meets the named milestone.",),
        "spec_audit": ("Spec loophole documented.", "Proposed fix supplied."),
        "reduction": ("Reduction argument is checkable.",),
        "dead_end": ("Failure reason and evidence supplied.",),
    }[kind]
    specific = [(verified, message) for message in special]
    if kind in SOLUTIONS:
        specific.append((reviewed_source, "Anti-loophole rule followed."))
        if report.get("verifier_report") is not None:
            specific.append((verified, "Registered verifier accepts the input."))

    verifier_status = ([NO_VERIFIER_LINE] if kind in SOLUTIONS and
                       report.get("verifier_report") is None else [])

    def checkboxes(checks):
        return [f"- [{'x' if checked else ' '}] {message}" for checked, message in checks]

    notes = reproduction_note(notes.strip(), entry["problem_id"], submission, files)
    if SHOWCASE in files:
        notes += " Showcase feed regenerated."
    return "\n".join([
        "## Contribution", "",
        f"- **Type:** {kind}",
        f"- **Problem:** {problem}",
        f"- **Submission file:** {submission}",
        f"- **Models / engines used:** {models}", "",
        "### Summary", (summary or entry.get("summary") or entry["approach"]).strip(), "",
        "## Checklist (all PRs)", *checkboxes(common), "",
        f"### {CHECK_SECTION[kind]}", *checkboxes(specific), *verifier_status, "",
        "## Notes for the maintainer", notes, "",
        f"Credited contributor @{entry['github_handle']}.", "",
    ])


def short_model(name):
    """Use concise forms of long, conventional engine labels."""
    if name.startswith("Python") and "exact" in name:
        return "Python exact"
    return name.replace("Lean 4.36.0", "Lean 4.36").replace("Mathlib v4.36.0", "Mathlib 4.36")


def form_title(problem, kind, description):
    label = kind.replace("_", " ").capitalize()
    bare = description.removeprefix(f"[{problem}] ").strip()
    bare = bare.removeprefix(label + ":").lstrip()
    return f"[{problem}] {label}: {bare}"


def compare_url(branch, title, body=None):
    query = {"expand": "1", "title": title}
    if body is not None:
        query["body"] = body
    base = f"https://github.com/{UPSTREAM}/compare/main...{FORK_OWNER}:{FORK_REPOSITORY}:{branch}"
    url = base + "?" + urlencode(query)
    if body is not None:
        check_primary_limits(url, body)
    return url


def check_primary_limits(url, body):
    if len(url.encode("ascii")) > MAX_PRIMARY_URL:
        raise ValueError(f"Encoded primary form is {len(url)} characters; shorten the summary or notes (maximum {MAX_PRIMARY_URL})")
    if not re.search(r"(?:^|\n)Credited contributor @[A-Za-z0-9-]+\.\n\Z", body):
        raise ValueError("Primary form body must end with the contributor credit line")


def verify_prefill(url, branch, title, body, *, legacy=False):
    """Require the right repository, fully-qualified branch and exact query values."""
    if urlsplit(url)._replace(query="") != urlsplit(compare_url(branch, title))._replace(query=""):
        raise ValueError(f"Incorrect GitHub compare target for {branch}")
    actual = parse_qs(urlsplit(url).query, keep_blank_values=True, strict_parsing=True)
    expected = {"expand": ["1"], "title": [title]}
    if body is not None:
        expected["body"] = [body]
        if not legacy:
            check_primary_limits(url, body)
    if actual != expected:
        raise ValueError(f"Prefill does not round-trip for {branch}")


def current_main_hold(row):
    check = row.get("current_main_check", {})
    if check.get("head") == row["sha"] and check.get("ok") is False:
        return check["reason"]
    return ""


def required_workflows(row):
    workflows = ["verify-pr.yml"]
    files = row.get("files", [])
    if any(path.endswith(".lean") for path in files):
        workflows.append("lean-verify.yml")
    return workflows


def fallback_filename(row):
    return f"{row['pid']}-{row['slug']}-form.md"


def render_fallback(row, body, *, status_note="", snapshot_only=False):
    verify_prefill(row["url"], row["branch"], row["title"], body)
    if not body.endswith("\n"):
        raise ValueError("The prefilled description must end in a newline")
    short = compare_url(row["branch"], row["title"])
    evidence = f"https://github.com/{FORK}/blob/{row['sha']}/{row['path']}"
    fence = "~" * max(3, 1 + max((len(m) for m in re.findall("~+", body)), default=0))
    status = f"{status_note}\n\n" if status_note else ""
    links = "" if snapshot_only else (
        f"**[Open the prefilled GitHub form]({row['url']})**\n\n"
        f"[Open the short GitHub form]({short}) if you need to copy the description below. "
    )
    handoff = "" if snapshot_only else "**Ready for Dot.** Dot performs final review and opens the upstream PR.\n\n"
    return (
        f"# {row['title']}\n\n"
        f"{handoff}{status}{links}"
        f"[Submission and evidence]({evidence})\n\n"
        f"## Title\n\n{fence}text\n{row['title']}\n{fence}\n\n"
        f"## Description\n\n{fence}markdown\n{body}{fence}\n"
    )
