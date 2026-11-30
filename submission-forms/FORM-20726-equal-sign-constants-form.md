# [FORM-20726] Solution: Popov Problem 7 equal unconditional sign constants

**Proof-scope review hold.** The tensor-Haar Lᵖ estimates needed for the claimed result remain in the written proof.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/2ef75e9d9fae1521b649537ebc6deed9a344ad24) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/2ef75e9d9fae1521b649537ebc6deed9a344ad24/submissions/solutions/FORM-20726/aghilliotti-equal-sign-constants.json)

## Title

~~~text
[FORM-20726] Solution: Popov Problem 7 equal unconditional sign constants
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20726
- **Submission file:** submissions/solutions/FORM-20726/aghilliotti-equal-sign-constants.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
Popov's Problem 7 has an affirmative answer for real 1 < p < infinity with p != 2, by a tensor Haar basis with an exact maximum sign norm on the first-coordinate subspace. At p=1 the classical obstruction applies.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20726/artifacts/aghilliotti-equal-sign-constants/EqualSigns.lean`. Printed p. 237, Problem 7. Lean checks the sharp mean bound, limiting gap and two-cell comparison under the estimates proved in SOLUTION.md. Open #1840 audits a distinct L1 complemented-subspace question.

Credited contributor @aghilliotti.
~~~
