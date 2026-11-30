# [ARXM-30062] Disprove equivalence of 1-almost-greedy and 1-semi-greedy bases in Question 4

[Open the GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30062-almost-not-semigreedy?expand=1&title=%5BARXM-30062%5D+Disprove+equivalence+of+1-almost-greedy+and+1-semi-greedy+bases+in+Question+4)

Use the copy button on the description below and paste it into the GitHub form.

## Title

~~~text
[ARXM-30062] Disprove equivalence of 1-almost-greedy and 1-semi-greedy bases in Question 4
~~~

## Description

~~~markdown
<!-- Thanks for contributing! One contribution per PR keeps review fast. -->

## Contribution

- **Type:** solution
- **Problem:** ARXM-30062
- **Submission file:** `submissions/solutions/ARXM-30062/aghilliotti-almost-not-semigreedy.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python 3 exact rational arithmetic

### Summary
Answers García's Question 4 in the negative through an explicit equivalent norm on real ℓ¹. The canonical normalized Schauder basis has Property (A) and is therefore 1-almost-greedy, yet a one-term Chebyshev greedy error of at least 16/15 exceeds an alternative error of 101/100.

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
The explicit norm on real ℓ¹ gives an infinite-dimensional Banach-space counterexample. The written proof establishes Property (A) for all vectors. For the stated three-coordinate witness every greedy one-term approximant has error at least 16/15, and an explicit alternative has exact error 101/100. Run python3 verify.py in the artifact directory to reproduce the rational calculations. The general norm and Schauder-basis arguments are in PROOF.md for human review.

Local repository checks passed. No problem-specific machine verifier is registered.

Proof file at `submissions/solutions/ARXM-30062/artifacts/aghilliotti-almost-not-semigreedy/PROOF.md`.

Credited contributor @aghilliotti.
~~~
