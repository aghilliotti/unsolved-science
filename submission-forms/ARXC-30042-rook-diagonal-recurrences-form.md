# [ARXC-30042] Solution: Problem 17: prove all nine rook-walk diagonal recurrences

**Upstream base recheck pending.** The saved form below is for reference until the current-base check passes.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/11d0389bfa712680aa4554280fcdb80b83fc98cc/submissions/solutions/ARXC-30042/aghilliotti-rook-diagonal-recurrences.json)

## Title

~~~text
[ARXC-30042] Solution: Problem 17: prove all nine rook-walk diagonal recurrences
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXC-30042
- **Submission file:** submissions/solutions/ARXC-30042/aghilliotti-rook-diagonal-recurrences.json
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact, C++ prime-field elimination

### Summary
Solves Chen and Kauers’s Problem 17 by proving all nine conjectured rook-diagonal recurrences in dimensions 4–12. A d-dimensional moment transition gives polynomial row certificates, checked against the original Mathematica coefficients in every dimension.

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
From the artifact directory run `python3 verify.py`. Checks all nine polynomial identities and n=0. The proof gives commands for original Mathematica comparison and prime-field rank.

Credited contributor @aghilliotti.
~~~
