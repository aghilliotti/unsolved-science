# [FORM-22048] Solution: Classify the most irregular connected graph at every order

**Proof-scope review hold.** The graph-to-algebra reduction using Schur and trace bounds and the bracket argument remain in the written proof.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/ccb1c414288c8c28ffdf1dee02f62b29c174d01f) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/ccb1c414288c8c28ffdf1dee02f62b29c174d01f/submissions/solutions/FORM-22048/aghilliotti-all-order-pineapple-irregularity.json)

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
- **Models / engines used:** GPT-6.2 Sol, Lean 4, Python 3, SymPy

### Summary
Completes Tait–Tobin Conjecture 3 at every order. The unique maximizer of adjacency spectral radius minus average degree is a pineapple with clique size 2 at n=3–7, 5 at n=8–9, and ceil(n/2)+1 for n≥10.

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
From the artifact directory run `python3 verify.py`. Tait–Tobin prove the large-order structure. The written spectral reduction and exact finite verifier cover lower orders. Lean checks the unbounded trace inequalities. Run `python tools/lean_check.py --require-compile submissions/solutions/FORM-22048/artifacts/aghilliotti-all-order-pineapple-irregularity/Tail.lean`.

Credited contributor @aghilliotti.
~~~
