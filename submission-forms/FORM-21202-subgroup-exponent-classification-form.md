# [FORM-21202] Solution: Classify finite groups satisfying the subgroup-exponent bound

**Upstream base recheck pending.** The saved form below is for reference until the current-base check passes.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/21b2ff87a04c68590372578b2fe628294d8ea713/submissions/solutions/FORM-21202/aghilliotti-subgroup-exponent-classification.json)

## Title

~~~text
[FORM-21202] Solution: Classify finite groups satisfying the subgroup-exponent bound
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21202
- **Submission file:** submissions/solutions/FORM-21202/aghilliotti-subgroup-exponent-classification.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib

### Summary
Solves Tărnăuceanu’s Problems 1 and 2. The finite groups meeting the subgroup-exponent bound are exactly the cyclic groups of deficient or perfect order, and this class is closed under subgroups and quotients.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21202/artifacts/aghilliotti-subgroup-exponent-classification/ExponentCount.lean`. Lean proves the classification and closure under subgroups and quotients. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
