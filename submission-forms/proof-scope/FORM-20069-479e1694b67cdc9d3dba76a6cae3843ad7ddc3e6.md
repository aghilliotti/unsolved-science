# [FORM-20069] Solution: Decide realization of a graded Betti table

**Proof-scope review hold.** The exact implementation accepts arbitrary input tables. Statement-level verification of the uniform Macaulay degree cutoff and the simultaneous flag criterion is pending.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/479e1694b67cdc9d3dba76a6cae3843ad7ddc3e6) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/479e1694b67cdc9d3dba76a6cae3843ad7ddc3e6/submissions/solutions/FORM-20069/aghilliotti-betti-table-recognition.json)

## Title

~~~text
[FORM-20069] Solution: Decide realization of a graded Betti table
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20069
- **Submission file:** submissions/solutions/FORM-20069/aghilliotti-betti-table-recognition.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib, SymPy

### Summary
Problem 8.1 has an exact algorithm for any finite graded Betti table. A simultaneous coordinate flag reduces each necessary determinantal height condition to a finite Macaulay matrix at the sharp uniform degree i(D-1)+1. Gröbner unit-ideal tests on its full-rank charts decide realizability.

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
Written proof and exact solver. Lean checks the Macaulay span and sharpness. Prior constructibility methods credited. In the artifact directory run `python verify.py` (116 slices, 19 tables). From root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20069/artifacts/aghilliotti-betti-table-recognition/BettiMacaulay.lean`.

Credited contributor @aghilliotti.
~~~
