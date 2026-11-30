# [FORM-22048] Solution: Classify the most irregular connected graph at every order

**Held for an accepted prior claim.** The all-orders pineapple theorem for Tait–Tobin Conjecture 3 was accepted in [upstream PR #2923](https://github.com/Okidoki9903/unsolved-science/pull/2923) as a reduction. Our independent proof and exact finite verification remain available for comparison. Dot should skip this submission.

[Our exact research branch](https://github.com/aghilliotti/unsolved-science/tree/d34d1689594192faee025b2ccdccd93cf92b5d64)

## Title

~~~text
[FORM-22048] Solution: Classify the most irregular connected graph at every order
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-22048
- **Submission file:** submissions/solutions/FORM-22048/aghilliotti-all-order-pineapple-irregularity.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4, Python 3, SymPy, C++ exact

### Summary
The unique maximizer is a pineapple. Its clique size is 2 for orders 3–7, 5 for 8–9, and ceil(n/2)+1 thereafter.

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
From the artifact directory run `python3 verify.py`. From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-22048/artifacts/aghilliotti-all-order-pineapple-irregularity/Tail.lean`. Published Brualdi–Solheid reduction. Lean verifies the actual graph and tail spectral comparisons. GCC/Python exhaust 172,061,505 finite cases under UBSan.

Credited contributor @aghilliotti.
~~~
