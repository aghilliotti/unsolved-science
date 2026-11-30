# [FORM-20457] Solution: Characterize basic-move connectivity with positive margins

**Proof-scope review hold.** Verification of the structural connectivity criterion for arbitrary support patterns and margins is pending.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/525364ef2c23e332fc9b0a83f25efb2733d00755) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/525364ef2c23e332fc9b0a83f25efb2733d00755/submissions/solutions/FORM-20457/aghilliotti-positive-margin-connectivity.json)

## Title

~~~text
[FORM-20457] Solution: Characterize basic-move connectivity with positive margins
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20457
- **Submission file:** submissions/solutions/FORM-20457/aghilliotti-positive-margin-connectivity.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36, Python exact

### Summary
Characterizes structural-zero patterns for positive-margin fibers with finite capacities and gives a sharp I+J-3 test for unbounded tables.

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
From the artifact directory run `python3 verify.py --verify`. From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20457/artifacts/aghilliotti-positive-margin-connectivity/Padding.lean`. Yoshida Problem 4. SOLUTION.md proves the cutoff and capacity criterion. Lean checks the padding lemma.

Credited contributor @aghilliotti.
~~~
