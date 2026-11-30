# [FORM-20333] Disprove the graph-energy maximizer in Conjecture 5.13

[Open the GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20333-graph-energy-counterexamples?expand=1&title=%5BFORM-20333%5D+Disprove+the+graph-energy+maximizer+in+Conjecture+5.13)

Use the copy button on the description below and paste it into the GitHub form.

## Title

~~~text
[FORM-20333] Disprove the graph-energy maximizer in Conjecture 5.13
~~~

## Description

~~~markdown
<!-- Thanks for contributing! One contribution per PR keeps review fast. -->

## Contribution

- **Type:** solution
- **Problem:** FORM-20333
- **Submission file:** `submissions/solutions/FORM-20333/aghilliotti-graph-energy-counterexamples.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact arithmetic, Lean 4.36.0

### Summary
Refutes Aouchiche, Caporossi and Hansen’s Conjecture 5.13. At 34 vertices and cycle rank five, attaching the hexagons to the four path vertices in counts (2,1,0,2) beats the proposed (3,0,0,2) maximizer by strictly more than 7871/500000 in adjacency energy. An analytic argument proves failure for every cycle rank r at least 256 at order 6r + 4, and for every r at least 400 at every conjectured order.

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
At order 34 and cycle rank five, moving one hexagon attachment gives a certified graph-energy improvement greater than 7871/500000. The finite counterexample settles the conjecture. The verifier computes the characteristic polynomials and isolates their roots by rational intervals; a separate symbolic computation independently reproduced both bounds. Run python check.py from the artifact directory. The Lean artifact checks the bracket arithmetic, and the written manuscript also constructs infinite families.

Local repository checks passed. No problem-specific machine verifier is registered.

Proof file at `submissions/solutions/FORM-20333/artifacts/aghilliotti-graph-energy-counterexamples/PROOF.md`.

Credited contributor @aghilliotti.
~~~
