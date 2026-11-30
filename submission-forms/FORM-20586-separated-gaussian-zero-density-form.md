# [FORM-20586] Solution: Gaussian zeros violate the upper-density bound

**Upstream base recheck pending.** The saved form below is for reference until the current-base check passes.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/71b4439fb80bb2c2dbf3c4303921ec8bd1cc0ddf/submissions/solutions/FORM-20586/aghilliotti-separated-gaussian-zero-density.json)

## Title

~~~text
[FORM-20586] Solution: Gaussian zeros violate the upper-density bound
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20586
- **Submission file:** submissions/solutions/FORM-20586/aghilliotti-separated-gaussian-zero-density.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36, Mathlib

### Summary
Lean disproves Gröchenig's Problem 4.12. An explicit bounded Gaussian shift series has upper zero density at least 2 and upper coefficient sign-change density at most 3/2.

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
Run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20586/artifacts/aghilliotti-separated-gaussian-zero-density/GaussianDensity.lean`. Lean checks the recorded density reversal. The sharper densities are written. PR #1809 audits P2.4. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
