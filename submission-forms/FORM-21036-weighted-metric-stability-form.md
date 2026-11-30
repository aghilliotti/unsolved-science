# [FORM-21036] Classify metric dimension under positive edge weights and perturbations

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21036-weighted-metric-stability?expand=1&title=%5BFORM-21036%5D+Classify+metric+dimension+under+positive+edge+weights+and+perturbations)

GitHub fills the title. Copy the description below into the form. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/ed6e6067b434ef9123b6c4264f6d5ba62019c9f0/submissions/solutions/FORM-21036/aghilliotti-weighted-metric-stability.json)

## Title

~~~text
[FORM-21036] Classify metric dimension under positive edge weights and perturbations
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21036
- **Submission file:** `submissions/solutions/FORM-21036/aghilliotti-weighted-metric-stability.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact arithmetic, Lean 4.36.0 / Mathlib

### Summary
Answers Geneson’s §3.2(2), (3) and (5) for finite connected simple graphs. Exactly the paths have invariant metric dimension under all positive edge weights. The proof describes rational weight strata and gives an exact procedure for the critical perturbation radius and its attainment.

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
Run `python3 check.py` in the artifact directory. Lean checks the singleton criterion in the unweighted case. PROOF.md proves the general weighted and robustness statements. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
