"""Render plain GitHub pull request forms and their short-link fallbacks."""
from pathlib import Path
import re
from urllib.parse import parse_qs, urlencode, urlsplit

from showcase_check import SHOWCASE

UPSTREAM = "Okidoki9903/unsolved-science"
FORK = "aghilliotti/unsolved-science"
FORK_OWNER, FORK_REPOSITORY = FORK.split("/")
SOLUTIONS = {"solution", "milestone"}

CHECK_SECTION = {
    "solution": "Solution / milestone",
    "milestone": "Solution / milestone",
    "spec_audit": "Spec audit",
    "reduction": "Reduction",
    "dead_end": "Dead end",
}
KIND_PREFIXES = {
    "solution": ("For a `solution`:",),
    "milestone": ("For a `milestone`:",),
    "spec_audit": ("`spec_issue.loophole`", "`spec_issue.proposed_fix`"),
    "reduction": ("`reduction.argument`",),
    "dead_end": ("`reason`",),
}
ARTIFACT_CHECK = "Scripts, proofs and evidence"
VERIFIER_CHECK = "The verifier input"
SOURCE_CHECK = "I read the problem's brief"
SPEC_CHECK = "I did not exploit an underspecified"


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


def render_form(template, path, entry, report, notes, reviewed_source, *, files=(), summary=None):
    """Fill only the parts of the upstream template relevant to this submission."""
    kind = entry["contribution_type"]
    problem = entry["problem_id"]
    if kind == "milestone":
        problem += f" / {entry['milestone_id']}"
    submission = Path(path).as_posix()
    proof_directory = (Path(submission).parent / "artifacts").as_posix() + "/"
    artifacts = [file for file in files if file not in {submission, SHOWCASE}]
    has_artifacts = bool(artifacts) and all(file.startswith(proof_directory) for file in artifacts)
    verified = bool(report["ok"])
    has_verifier = report.get("verifier_report") is not None
    sections = checklist_items(template)

    lines = [
        "## Contribution",
        "",
        f"- **Type:** {kind}",
        f"- **Problem:** {problem}",
        f"- **Submission file:** `{submission}`",
        f"- **Models / engines used:** {', '.join(entry['models_or_engines'])}",
        "",
        "### Summary",
        summary or entry.get("summary") or entry["approach"],
        "",
        "## Checklist (all PRs)",
        "",
    ]
    for label in sections["Checklist (all PRs)"]:
        if label.startswith(ARTIFACT_CHECK) and not has_artifacts:
            continue
        checked = verified and (reviewed_source or not label.startswith(SOURCE_CHECK))
        lines.append(f"- [{'x' if checked else ' '}] {label}")
    specific = CHECK_SECTION[kind]
    prefixes = KIND_PREFIXES[kind]
    if kind in SOLUTIONS:
        prefixes += (SPEC_CHECK,)
        if has_verifier:
            prefixes += (VERIFIER_CHECK,)
    selected = [label for label in sections[specific] if label.startswith(prefixes)]
    if len(selected) != len(prefixes):
        raise ValueError(f"Missing required checklist items in upstream section {specific!r}")
    lines.extend(["", f"### {specific}"])
    for label in selected:
        checked = verified and (reviewed_source or not label.startswith(SPEC_CHECK))
        lines.append(f"- [{'x' if checked else ' '}] {label}")
    if SHOWCASE in files:
        notes = notes.strip() + "\n\nThe branch includes the showcase feed regenerated for this submission."
    lines.extend(["", "## Notes for the maintainer", notes.strip(), "",
                  f"Credited contributor @{entry['github_handle']}.", ""])
    return "\n".join(lines)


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
    return base + "?" + urlencode(query)


def verify_prefill(url, branch, title, body):
    """Require the right repository, fully-qualified branch and exact query values."""
    if urlsplit(url)._replace(query="") != urlsplit(compare_url(branch, title))._replace(query=""):
        raise ValueError(f"Incorrect GitHub compare target for {branch}")
    actual = parse_qs(urlsplit(url).query, keep_blank_values=True, strict_parsing=True)
    expected = {"expand": ["1"], "title": [title]}
    if body is not None:
        expected["body"] = [body]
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
    if SHOWCASE in files and any(path.endswith(".lean") for path in files):
        workflows.append("lean-verify.yml")
    return workflows


def fallback_filename(row):
    return f"{row['pid']}-{row['slug']}-form.md"


def render_fallback(row, body, *, status_note=""):
    verify_prefill(row["url"], row["branch"], row["title"], body)
    if not body.endswith("\n"):
        raise ValueError("The prefilled description must end in a newline")
    short = compare_url(row["branch"], row["title"])
    evidence = f"https://github.com/{FORK}/blob/{row['sha']}/{row['path']}"
    fence = "~" * max(3, 1 + max((len(m) for m in re.findall("~+", body)), default=0))
    status = f"{status_note}\n\n" if status_note else ""
    return (
        f"# {row['title']}\n\n"
        f"{status}"
        f"**[Open the prefilled GitHub form]({row['url']})**\n\n"
        f"[Open the short GitHub form]({short}) if you need to copy the description below. "
        f"[Submission and evidence]({evidence})\n\n"
        f"## Title\n\n{fence}text\n{row['title']}\n{fence}\n\n"
        f"## Description\n\n{fence}markdown\n{body}{fence}\n"
    )
