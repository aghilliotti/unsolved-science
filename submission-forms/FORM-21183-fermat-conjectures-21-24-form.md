# [FORM-21183] Classify Coman’s Fermat Conjectures 21–24 under both conventions

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21183-classify-fermat-conjectures?expand=1&title=%5BFORM-21183%5D+Classify+Coman%E2%80%99s+Fermat+Conjectures+21%E2%80%9324+under+both+conventions)

GitHub fills the title. Copy the description below into the form. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/fd56e27870bb390f0ede1657708c8ffd9d3deb24/submissions/solutions/FORM-21183/aghilliotti-fermat-conjectures-21-24.json)

## Title

~~~text
[FORM-21183] Classify Coman’s Fermat Conjectures 21–24 under both conventions
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21183
- **Submission file:** `submissions/solutions/FORM-21183/aghilliotti-fermat-conjectures-21-24.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36.0, Mathlib v4.36.0

### Summary
Under the source’s aⁿ≡a convention, Conjectures 21–23 hold and both bases in Conjecture 24 work exactly when k≢1 mod p. The proof also classifies the four claims under the exponent-minus-one convention, including its exceptions.

## Checklist (all PRs)

- [x] The file was created with `python tools/unsolved.py submit-init` or `graveyard-add`, or follows `submissions/README.md` exactly.
- [x] `python tools/unsolved.py check <my file>` passes locally.
- [x] I only used my public GitHub handle (no real name, email or other personal data).
- [x] Scripts, proofs and evidence live under `submissions/solutions/<ID>/artifacts/` or `submissions/graveyard/<ID>/artifacts/` (never a top-level `artifacts/` folder).
- [x] I read the problem's brief (`python tools/unsolved.py brief <ID>`) and its known dead ends.
- [x] This PR does not modify `verifiers/`, `tools/`, `scripts/`, `schemas/` or `.github/` (or I explain why below).

### Solution / milestone
- [x] For a `solution`: the verifier reports `record_status: new_record` (when it tracks records), or I explain why the claim solves the open problem.
- [x] I did not exploit an underspecified definition (anti-loophole rule). If I found one, I filed a spec audit instead.

## Notes for the maintainer
Check ShiftedFermat.lean with `python tools/lean_check.py --require-compile submissions/solutions/FORM-21183/artifacts/aghilliotti-fermat-conjectures-21-24/ShiftedFermat.lean` from the repository root. Earlier PR #668 concerns Conjecture 19. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
