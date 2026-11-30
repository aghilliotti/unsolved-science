# [FORM-20408] Exclude a proposed vertex of the four-dimensional torus coloring region

[Open the GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20408-torus-prime-gap?expand=1&title=%5BFORM-20408%5D+Exclude+a+proposed+vertex+of+the+four-dimensional+torus+coloring+region)

Use the copy button on the description below and paste it into the GitHub form.

## Title

~~~text
[FORM-20408] Exclude a proposed vertex of the four-dimensional torus coloring region
~~~

## Description

~~~markdown
<!-- Thanks for contributing! One contribution per PR keeps review fast. -->

## Contribution

- **Type:** solution
- **Problem:** FORM-20408
- **Submission file:** `submissions/solutions/FORM-20408/aghilliotti-torus-prime-gap.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact modular arithmetic, Lean 4.36

### Summary
Refutes the proposed convex hull in §6 of the Leader collection. Every balanced four-dimensional torus colouring satisfies 80 p_R − 64 p_B ≤ 25 − 1/32^4, which excludes its proposed vertex (5/8,25/64). The proof also rules out independent exact r-covers on Z^m whenever r ≥ 2 and 2m+r is prime, including the first unresolved case (m,r)=(4,3) in Gray and Johnson's paper.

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
The explicit positive gap disproves the proposed convex hull in Section 6, including in the asymptotic region. This addresses the proposed answer to Gray and Johnson’s Question 10; the full region remains to be determined. The proof rules out the independent exact cover at (4,3). Python and Lean check the finite spectral obstruction for all 14,641 modes. The periodicity and quantitative gap arguments are in SOLUTION.md.

Local repository checks passed. No problem-specific machine verifier is registered.

Proof file at `submissions/solutions/FORM-20408/artifacts/aghilliotti-torus-prime-gap/Spectrum.lean`.

Credited contributor @aghilliotti.
~~~
