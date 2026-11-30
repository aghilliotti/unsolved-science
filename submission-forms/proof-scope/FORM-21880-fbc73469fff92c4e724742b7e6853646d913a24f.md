# [FORM-21880] Solution: Exact criteria for ordered Clifford lifting

**Proof-scope review hold.** Lean verifies the coefficient and ordered lifting criteria. The submission metadata must point to that proof and distinguish the written determinant and quaternion extensions.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/fbc73469fff92c4e724742b7e6853646d913a24f) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/fbc73469fff92c4e724742b7e6853646d913a24f/submissions/solutions/FORM-21880/aghilliotti-clifford-lifting.json)

## Title

~~~text
[FORM-21880] Solution: Exact criteria for ordered Clifford lifting
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21880
- **Submission file:** submissions/solutions/FORM-21880/aghilliotti-clifford-lifting.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib, SymPy

### Summary
For §6.5, every dual part lifts a prescribed ordered Clifford factorization uniquely exactly when all pairwise grade-twisted Sylvester operators are invertible. A quotient and remainder recursion gives exact compatibility for arbitrary dual parts, including singular systems.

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
From the artifact directory run `python3 verify.py`. Ordered lifting only. Lean proves both exact criteria. The determinant and Clifford identification are written. From repository root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-21880/artifacts/aghilliotti-clifford-lifting/Lift.lean`. The exact Python replay checks 56 systems. #1853 concerns alias FORM-21756 Theorem 3.

Credited contributor @aghilliotti.
~~~
