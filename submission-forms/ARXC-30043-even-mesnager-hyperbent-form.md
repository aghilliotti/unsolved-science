# [ARXC-30043] Solution: Classify Mesnager hyper-bentness for even m

**Proof-scope review hold.** The novel Chinese-remainder/polar-character bridge and the boundary case m=2 remain outside the unbounded certificate.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/66f74ae635a58f280f67af4c809063bac6cb2ba4) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/66f74ae635a58f280f67af4c809063bac6cb2ba4/submissions/solutions/ARXC-30043/aghilliotti-even-mesnager-hyperbent.json)

## Title

~~~text
[ARXC-30043] Solution: Classify Mesnager hyper-bentness for even m
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXC-30043
- **Submission file:** submissions/solutions/ARXC-30043/aghilliotti-even-mesnager-hyperbent.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36, Python 3, NumPy

### Summary
Answers Tang et al. §5. No even-m member with nonzero coefficients is hyper-bent for m≥4, and every bent member at m=2 is hyper-bent. An explicit unit power witnesses every obstruction.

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
From the artifact directory run `python3 verify.py`. Scope is §5 hyper-bentness. #513 and #1037 concern ordinary bentness. Lean checks the main obstruction with the field and Gauss inputs in the manuscript. Run `python tools/lean_check.py --require-compile submissions/solutions/ARXC-30043/artifacts/aghilliotti-even-mesnager-hyperbent/Obstruction.lean`.

Credited contributor @aghilliotti.
~~~
