# [FORM-21575] Solution: Exact rainbow three-term progression thresholds

**Proof-scope review hold.** Lean and exact finite checks cover the upper and finite residual cases. The geometric and color-coarsening reductions for the lower bound remain in the written proof.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/918c565c24b77ac9374f3958b345775519428d9c) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/918c565c24b77ac9374f3958b345775519428d9c/submissions/solutions/FORM-21575/aghilliotti-rainbow-three-term-threshold.json)

## Title

~~~text
[FORM-21575] Solution: Exact rainbow three-term progression thresholds
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21575
- **Submission file:** submissions/solutions/FORM-21575/aghilliotti-rainbow-three-term-threshold.json
- **Models / engines used:** GPT-6.2 Sol, Python 3, C++20, Lean 4

### Summary
Solves Problem 25 for every positive k. For k=8a+b the rainbow 3-AP threshold is 17a+(2,3,5,8,10,12,14,16)[b], except k=3 and 7 give 9 and 17.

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
From the artifact directory run `python3 verify.py`. Prior periodic large-k results are cited. Lean checks all upper colorings, tail arithmetic and the least threshold. Written geometry and two exact C++ exclusions supply its lower-bound inputs. Run `python tools/lean_check.py --require-compile submissions/solutions/FORM-21575/artifacts/aghilliotti-rainbow-three-term-threshold/Threshold.lean`.

Credited contributor @aghilliotti.
~~~
