# [FORM-21135] Solution: Chebyshev polynomials with no compact orthogonality measure in Problem 5.3

**Upstream base recheck pending.** The saved form below is for reference until the current-base check passes.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/68eb000162b1e146a8a8e705dde9d4fc960c9a56/submissions/solutions/FORM-21135/aghilliotti-chebyshev-orthogonality.json)

## Title

~~~text
[FORM-21135] Solution: Chebyshev polynomials with no compact orthogonality measure in Problem 5.3
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21135
- **Submission file:** submissions/solutions/FORM-21135/aghilliotti-chebyshev-orthogonality.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36

### Summary
Answers Problem 5.3 negatively. An explicit coefficient norm has unique monic Chebyshev polynomials in every degree, yet no compactly supported probability measure makes even the positive-degree minimizers pairwise orthogonal.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21135/artifacts/aghilliotti-chebyshev-orthogonality/Counterexample.lean`. Lean checks the norm, unique minimizers, and failure of orthogonality for every compact probability measure. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
