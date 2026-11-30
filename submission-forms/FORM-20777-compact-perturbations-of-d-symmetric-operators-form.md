# [FORM-20777] Solution: Compact perturbations of D-symmetric operators are not norm closed

**Read-only review copy.** Upstream main advanced during the readiness check. The form remains on hold for a current-base replay.

Fork head `3c01a07a5798c19d397dc69b8518be98f64dcff3` passed the merge replay against upstream `35a7da72a5159124371838f8afd40661c5aafb13` at 2026-11-30 12:36 UTC.

[Verify submissions & catalog](https://github.com/aghilliotti/unsolved-science/actions/runs/46416528912) · [Lean 4 formal verification](https://github.com/aghilliotti/unsolved-science/actions/runs/46416534722)

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/3c01a07a5798c19d397dc69b8518be98f64dcff3/submissions/solutions/FORM-20777/aghilliotti-compact-perturbations-of-d-symmetric-operators.json)

## Title

~~~text
[FORM-20777] Solution: Compact perturbations of D-symmetric operators are not norm closed
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20777
- **Submission file:** submissions/solutions/FORM-20777/aghilliotti-compact-perturbations-of-d-symmetric-operators.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36.0

### Summary
Answers the norm-closure question negatively. The zero-first-weight limit of infinite-multiplicity D-symmetric shifts has an adjoint-derivation block that no compact perturbation can remove. An additional square-zero partial isometry has exact distance 1/2 from the set.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20777/artifacts/aghilliotti-compact-perturbations-of-d-symmetric-operators/Nonclosure.lean`. Mecheri §2 p. 80. Run the pinned Lean checker on Nonclosure.lean. Its two hypotheses and the additional distance theorem are proved in SOLUTION.md.

Credited contributor @aghilliotti.
~~~
