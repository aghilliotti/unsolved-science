# [FORM-20489] Solution: Six-point quasi-contraction with no fixed point

**Read-only review copy.** Upstream main advanced during the readiness check. The form remains on hold for a current-base replay.

Fork head `73f67979a1bfa823524de7d3ec3e7a8edc27aeb3` passed the merge replay against upstream `35a7da72a5159124371838f8afd40661c5aafb13` at 2026-11-30 12:36 UTC.

[Verify submissions & catalog](https://github.com/aghilliotti/unsolved-science/actions/runs/46416455940) · [Lean 4 formal verification](https://github.com/aghilliotti/unsolved-science/actions/runs/46416460619)

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/73f67979a1bfa823524de7d3ec3e7a8edc27aeb3/submissions/solutions/FORM-20489/aghilliotti-small-quasi-contraction.json)

## Title

~~~text
[FORM-20489] Solution: Six-point quasi-contraction with no fixed point
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20489
- **Submission file:** submissions/solutions/FORM-20489/aghilliotti-small-quasi-contraction.json
- **Models / engines used:** GPT-6.2 Sol (medium), Z3, Python 3, Lean 4.36, Mathlib

### Summary
Six points and two-element images refute §2 at coefficient 4/5. Lean proves the exact five-term all-pairs Hausdorff statement fails.

### Checklist (all PRs)
- [x] Submission layout follows repository rules.
- [x] Local CLI and PR-diff checks passed.
- [x] Public handle only.
- [x] Artifacts stay in the problem folder.
- [x] Problem brief and known dead ends reviewed.
- [x] Verifiers, tools, scripts, schemas and workflows unchanged.

### Solution / milestone
- [x] Named source question addressed in the stated domain.
- [x] Anti-loophole rule followed.
- No registered verifier. Manual statement review.

### Notes for the maintainer
Run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20489/artifacts/aghilliotti-small-quasi-contraction/QuasiCounterexample.lean`. Lu et al. give a positive subrange and a cyclic example.

Credited contributor @aghilliotti.
~~~
