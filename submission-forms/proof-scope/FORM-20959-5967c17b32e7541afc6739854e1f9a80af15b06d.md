# [FORM-20959] Solution: Euler Sombor extremizers at fixed domination

**Proof-scope review hold.** The Lean artifact verifies supporting inequalities, and exact graph tests cover finite orders. The global graph classification and eventual extremal-family proof remain in the manuscript.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/5967c17b32e7541afc6739854e1f9a80af15b06d) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/5967c17b32e7541afc6739854e1f9a80af15b06d/submissions/solutions/FORM-20959/aghilliotti-sombor-extremizers.json)

## Title

~~~text
[FORM-20959] Solution: Euler Sombor extremizers at fixed domination
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20959
- **Submission file:** submissions/solutions/FORM-20959/aghilliotti-sombor-extremizers.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Python exact

### Summary
Solves Problem 5.1 for fixed order and domination number. An exact grammar gives all minima and maxima. Explicit families apply above a proved cutoff.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20959/artifacts/aghilliotti-sombor-extremizers/Euler.lean`. From the artifact directory run `python3 saturated.py` and `python3 exact.py 8 3 2`. Lean checks bounds and tie lemmas. The manuscript proves graph scope. #769 concerns Problem 5.2.

Credited contributor @aghilliotti.
~~~
