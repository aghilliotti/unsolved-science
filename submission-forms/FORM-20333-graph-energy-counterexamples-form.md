# [FORM-20333] Disprove the graph-energy maximizer in Conjecture 5.13

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20333-graph-energy-counterexamples?expand=1&title=%5BFORM-20333%5D+Disprove+the+graph-energy+maximizer+in+Conjecture+5.13)

GitHub fills the title. Copy the description below into the form. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/175273f08ec618efa959dc8b8f8494423e5fc034/submissions/solutions/FORM-20333/aghilliotti-graph-energy-counterexamples.json)

## Title

~~~text
[FORM-20333] Disprove the graph-energy maximizer in Conjecture 5.13
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20333
- **Submission file:** `submissions/solutions/FORM-20333/aghilliotti-graph-energy-counterexamples.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact arithmetic, Lean 4.36.0

### Summary
Refutes Aouchiche, Caporossi and Hansen’s Conjecture 5.13. At 34 vertices and cycle rank five, the attachment counts (2,1,0,2) beat the proposed (3,0,0,2) by strictly more than 7871/500000 in adjacency energy.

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
Run `python3 check.py` in the artifact directory for exact characteristic polynomials and root bounds. Lean checks bracket arithmetic. PROOF.md proves the finite comparison and the infinite extensions. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
