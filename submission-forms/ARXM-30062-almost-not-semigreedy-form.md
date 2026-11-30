# [ARXM-30062] Disprove equivalence of 1-almost-greedy and 1-semi-greedy bases in Question 4

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30062-almost-not-semigreedy?expand=1&title=%5BARXM-30062%5D+Disprove+equivalence+of+1-almost-greedy+and+1-semi-greedy+bases+in+Question+4)

GitHub fills the title. Copy the description below into the form. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/fa0a485558169b1075a2d12b591af63e8bd671fb/submissions/solutions/ARXM-30062/aghilliotti-almost-not-semigreedy.json)

## Title

~~~text
[ARXM-30062] Disprove equivalence of 1-almost-greedy and 1-semi-greedy bases in Question 4
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXM-30062
- **Submission file:** `submissions/solutions/ARXM-30062/aghilliotti-almost-not-semigreedy.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python 3 exact rational arithmetic

### Summary
Answers García’s Question 4 in the negative. An explicit norm on real ℓ¹ gives a normalized Schauder basis with Property (A), hence 1-almost-greedy. Its one-term Chebyshev greedy error is at least 16/15, while an alternative has error 101/100.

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
Run `python3 verify.py` in the artifact directory for the exact rational witness. PROOF.md proves the norm, basis and Property (A) assertions for all vectors. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
