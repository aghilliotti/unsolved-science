# [ARXM-30020] Prove the sharp order-27 stability threshold in Holtz–Schneider Problem 3a(i)

[Open the GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30020-holtz-stability-threshold?expand=1&title=%5BARXM-30020%5D+Prove+the+sharp+order-27+stability+threshold+in+Holtz%E2%80%93Schneider+Problem+3a%28i%29)

Use the copy button on the description below and paste it into the GitHub form.

## Title

~~~text
[ARXM-30020] Prove the sharp order-27 stability threshold in Holtz–Schneider Problem 3a(i)
~~~

## Description

~~~markdown
<!-- Thanks for contributing! One contribution per PR keeps review fast. -->

## Contribution

- **Type:** solution
- **Problem:** ARXM-30020
- **Submission file:** `submissions/solutions/ARXM-30020/aghilliotti-holtz-stability-threshold.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact integer and rational arithmetic

### Summary
Solves Holtz–Schneider Problem 3a for class (i). Every Holtz Toeplitz–Hessenberg matrix of order at most 27 is positive stable across the entire parameter interval 0<t<1. A_{28,13,1/5} is an unstable GKK tau-matrix, making 27 the sharp universal threshold for this family. Exact positivity certificates cover all 5,850 nontrivial symbolic Hurwitz minors below order 28, and independent exact elimination verifies the negative order-25 Hurwitz minor of the witness.

## Checklist (all PRs)

- [x] The file was created with `python tools/unsolved.py submit-init` or `graveyard-add`, or follows `submissions/README.md` exactly.
- [x] `python tools/unsolved.py check <my file>` passes locally.
- [x] I only used my public GitHub handle (no real name, email or other personal data).
- [ ] Scripts, proofs and evidence live under `submissions/solutions/<ID>/artifacts/` or `submissions/graveyard/<ID>/artifacts/` (never a top-level `artifacts/` folder).
- [x] I read the problem's brief (`python tools/unsolved.py brief <ID>`) and its known dead ends.
- [x] This PR does not modify `verifiers/`, `tools/`, `scripts/`, `schemas/` or `.github/` (or I explain why below).

### Solution / milestone
- [ ] The verifier input is in `payload` (or a `.json` `artifact_file`) and the registered verifier accepts it.
- [x] For a `solution`: the verifier reports `record_status: new_record` (when it tracks records), or I explain why the claim solves the open problem.
- [ ] For a `milestone`: the result meets the milestone's stated criteria.
- [x] I did not exploit an underspecified definition (anti-loophole rule). If I found one, I filed a spec audit instead.

### Spec audit
- [ ] `spec_issue.loophole` shows a concrete way to satisfy the current wording without solving the problem.
- [ ] `spec_issue.proposed_fix` gives exact replacement wording or an extra check.

### Reduction
- [ ] `reduction.argument` is complete enough for a maintainer to check step by step.

### Dead end
- [ ] `reason` gives the exact mathematical, physical or empirical reason the approach fails, with a reference if possible.

## Notes for the maintainer
The result determines the exact threshold for the specified Toeplitz–Hessenberg family over its entire parameter range. The exact verifier checks 5,850 Hurwitz minors and a negative minor at order 28. Run python3 verify.py in the artifact directory and compare against stability.csv. PR #606 addresses Problem 3c under the same catalog ID. This submission answers the distinct Problem 3a(i); the thresholds for classes (ii)–(iv) remain open here.

Local repository checks passed. No problem-specific machine verifier is registered.

Proof file at `submissions/solutions/ARXM-30020/artifacts/aghilliotti-holtz-stability-threshold/verify.py`.

Credited contributor @aghilliotti.
~~~
