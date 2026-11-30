# [FORM-21036] Classify metric dimension under positive edge weights and perturbations

[Open the GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21036-weighted-metric-stability?expand=1&title=%5BFORM-21036%5D+Classify+metric+dimension+under+positive+edge+weights+and+perturbations)

Use the copy button on the description below and paste it into the GitHub form.

## Title

~~~text
[FORM-21036] Classify metric dimension under positive edge weights and perturbations
~~~

## Description

~~~markdown
<!-- Thanks for contributing! One contribution per PR keeps review fast. -->

## Contribution

- **Type:** solution
- **Problem:** FORM-21036
- **Submission file:** `submissions/solutions/FORM-21036/aghilliotti-weighted-metric-stability.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact arithmetic, Lean 4.36.0 / Mathlib

### Summary
Answers Geneson's weighted metric dimension questions in Section 3.2(2), (3), and (5). Metric dimension is invariant over positive edge weights exactly for paths. Exact dimension strata admit descriptions by rational polyhedral cones. A finite rational linear-programming procedure gives the critical perturbation radius and its attainment. A criterion using two disjoint connected sets characterizes the landmarks that resolve for every positive weighting.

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
This answers Section 3.2, Questions (2), (3), and (5), for connected finite simple graphs. Invariance under every positive weighting characterizes paths. The general proof describes the sets of weights with each metric dimension and gives exact perturbation tests. Lean proves the path characterization for a singleton resolving an unweighted graph; the weighted and robustness proofs are in PROOF.md. Run python check.py in the artifact directory for the exact finite checks. The original paper describes AI-assisted question generation and requests independent novelty assessment.

Local repository checks passed. No problem-specific machine verifier is registered.

Proof file at `submissions/solutions/FORM-21036/artifacts/aghilliotti-weighted-metric-stability/PROOF.md`.

Credited contributor @aghilliotti.
~~~
