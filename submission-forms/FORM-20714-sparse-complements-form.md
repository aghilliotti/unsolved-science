# [FORM-20714] Solution: Realize every density for highly sparse sets

**Read-only review copy.** Upstream main advanced during the readiness check. The form remains on hold for a current-base replay.

Fork head `25c86a6d39b0ffb9109dab2da22e5f575584b912` passed the merge replay against upstream `35a7da72a5159124371838f8afd40661c5aafb13` at 2026-11-30 12:36 UTC.

[Verify submissions & catalog](https://github.com/aghilliotti/unsolved-science/actions/runs/46415137818) · [Lean 4 formal verification](https://github.com/aghilliotti/unsolved-science/actions/runs/46415143152)

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/25c86a6d39b0ffb9109dab2da22e5f575584b912/submissions/solutions/FORM-20714/aghilliotti-sparse-complements.json)

## Title

~~~text
[FORM-20714] Solution: Realize every density for highly sparse sets
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20714
- **Submission file:** submissions/solutions/FORM-20714/aghilliotti-sparse-complements.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36 with pinned Mathlib

### Summary
Answers Chu's revised Question 2.1. For every nonempty highly sparse B and every α in [0,1], some A+B has asymptotic density α.

## Checklist (all PRs)
- [x] Submission layout follows repository rules.
- [x] Local CLI and PR-diff checks passed.
- [x] Public handle only.
- [x] Artifacts stay in the problem folder.
- [x] Problem brief and known dead ends reviewed.
- [x] Verifiers, tools, scripts, schemas and workflows unchanged.

### Solution / milestone
- [x] Solves the named source question.
- [x] Anti-loophole rule followed.
- No registered verifier. Manual statement review.

## Notes for the maintainer
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20714/artifacts/aghilliotti-sparse-complements/HighlySparseComplements.lean`. HighlySparseComplements.lean verifies the full Question 2.1 theorem with pinned Mathlib. proof.md explains the rotation argument and credits the known finite case and Chu's 2022 correction. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
