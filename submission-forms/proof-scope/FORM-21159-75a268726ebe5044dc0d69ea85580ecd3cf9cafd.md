# [FORM-21159] Solution: Lee Problem 4: exact minimum Potapov degree

**Proof-scope review hold.** The Hardy multiplier and divisor correspondence and the full minimum-degree theorem remain in the written proof.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/75a268726ebe5044dc0d69ea85580ecd3cf9cafd) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/75a268726ebe5044dc0d69ea85580ecd3cf9cafd/submissions/solutions/FORM-21159/aghilliotti-minimum-potapov-degree.json)

## Title

~~~text
[FORM-21159] Solution: Lee Problem 4: exact minimum Potapov degree
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21159
- **Submission file:** submissions/solutions/FORM-21159/aghilliotti-minimum-potapov-degree.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
Lee's Problem 4 is affirmative. For every hyponormal block Toeplitz operator with finite self-commutator rank r, the smallest determinant degree among finite Blaschke–Potapov products in its Cowen set is exactly r.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21159/artifacts/aghilliotti-minimum-potapov-degree/FiniteDefect.lean`. Printed p. 36, Problem 4. Lean checks the realization, transfer recursion and degree bound. SOLUTION.md proves the Hardy-space steps. The dissertation distinguishes the August result. Final Wiley theorems were unavailable. #2045 is a spec audit.

Credited contributor @aghilliotti.
~~~
