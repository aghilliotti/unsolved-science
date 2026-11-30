# [FORM-20509] Solution: Gaussian collision eigenvalues condense into absolutely continuous spectrum

**Proof-scope review hold.** Lean covers supporting lemmas. The spectral theorem and the claimed full spectral limit remain in the reviewed written proof.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/52b3459eb930158c4c15fe7059f39b17a2b5a5af) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/52b3459eb930158c4c15fe7059f39b17a2b5a5af/submissions/solutions/FORM-20509/aghilliotti-gaussian-spectral-condensation.json)

## Title

~~~text
[FORM-20509] Solution: Gaussian collision eigenvalues condense into absolutely continuous spectrum
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20509
- **Submission file:** submissions/solutions/FORM-20509/aghilliotti-gaussian-spectral-condensation.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36.0

### Summary
Melnikov’s Gaussian spectral-condensation question has a positive answer in the source’s weighted Hilbert space. The limit’s absolutely continuous spectrum is the nonnegative axis, and every positive interval eventually contains arbitrarily many truncated eigenvalues.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20509/artifacts/aghilliotti-gaussian-spectral-condensation/Kernel.lean`. Written weighted-limit proof uses a verified Mourre estimate. Lean checks the half-density cancellation, log shell, packet bounds and compact operator algebra.

Credited contributor @aghilliotti.
~~~
