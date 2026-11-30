# [FORM-20603] Solution: Nielsen beta Problem 1 at every derivative order

**Upstream base recheck pending.** The saved form below is for reference until the current-base check passes.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/916f3b60f38f061100f33db87873d317c61cb908/submissions/solutions/FORM-20603/aghilliotti-nielsen-beta-ratio-shape.json)

## Title

~~~text
[FORM-20603] Solution: Nielsen beta Problem 1 at every derivative order
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20603
- **Submission file:** submissions/solutions/FORM-20603/aghilliotti-nielsen-beta-ratio-shape.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36.0

### Summary
Answers Nielsen beta Problem 1 for every derivative order. The ratio x beta^(n+1)(x)/beta^(n)(x) is neither increasing nor decreasing on x>0. Lean proves that the gap below -(n+1) is strictly positive and that it is bounded above by 2(n+1)min(x,1/x).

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20603/artifacts/aghilliotti-nielsen-beta-ratio-shape/Nielsen.lean`. Source §2(9). Theorem 3 treats n=1. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
