# [ARXM-30020] Prove the sharp order-27 stability threshold in Holtz–Schneider Problem 3a(i)

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30020-holtz-stability-threshold?expand=1&title=%5BARXM-30020%5D+Prove+the+sharp+order-27+stability+threshold+in+Holtz%E2%80%93Schneider+Problem+3a%28i%29)

GitHub fills the title. Copy the description below into the form. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/e27bdcd2dc6e1c834f1fdfa4b1f02147c49a7ea2/submissions/solutions/ARXM-30020/aghilliotti-holtz-stability-threshold.json)

## Title

~~~text
[ARXM-30020] Prove the sharp order-27 stability threshold in Holtz–Schneider Problem 3a(i)
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXM-30020
- **Submission file:** `submissions/solutions/ARXM-30020/aghilliotti-holtz-stability-threshold.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact integer and rational arithmetic

### Summary
Solves Problem 3a(i). The Holtz Toeplitz–Hessenberg family is positive stable through order 27 for all 0<t<1. The order-28 matrix A_{28,13,1/5} is unstable, making 27 sharp. Classes (ii)–(iv) remain open here.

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
Run `python3 verify.py > reproduced.csv` in the artifact directory and compare with stability.csv. It checks 5,850 symbolic Hurwitz minors and the witness’s negative order-25 minor. Open PR #606 addresses Problem 3c under the same ID. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
