# [FORM-21137] Solution: Rational gap masses do not force a polynomial Julia set

**Proof-scope review hold.** Lean checks the polynomial obstruction. The construction of the compact set and the critical data connecting it to the example remain in the written proof.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/8b5cd6374bb89fb3e1b033aa02830658220fdcf1) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/8b5cd6374bb89fb3e1b033aa02830658220fdcf1/submissions/solutions/FORM-21137/aghilliotti-rational-gap-julia-obstruction.json)

## Title

~~~text
[FORM-21137] Solution: Rational gap masses do not force a polynomial Julia set
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21137
- **Submission file:** submissions/solutions/FORM-21137/aghilliotti-rational-gap-julia-obstruction.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
An explicit dyadic comb gives a regular nonpolar real compact set with rational equilibrium masses at every gap and no nonlinear polynomial preimage presentation. This answers both yes-or-no questions in Alpan–Goncharov Problem 9 negatively.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21137/artifacts/aghilliotti-rational-gap-julia-obstruction/GapObstruction.lean`. DRNA §3 Problem 9. Run the pinned Lean checker on GapObstruction.lean. Lean checks the polynomial and chain-rule obstruction, and the manuscript supplies the published comb and Green-function bridges.

Credited contributor @aghilliotti.
~~~
