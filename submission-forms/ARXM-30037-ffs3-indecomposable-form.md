# [ARXM-30037] Prove Minkowski indecomposability of every FFS3 realization

[Open the GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30037-ffs3-indecomposable?expand=1&title=%5BARXM-30037%5D+Prove+Minkowski+indecomposability+of+every+FFS3+realization)

Use the copy button on the description below and paste it into the GitHub form.

## Title

~~~text
[ARXM-30037] Prove Minkowski indecomposability of every FFS3 realization
~~~

## Description

~~~markdown
<!-- Thanks for contributing! One contribution per PR keeps review fast. -->

## Contribution

- **Type:** solution
- **Problem:** ARXM-30037
- **Submission file:** `submissions/solutions/ARXM-30037/aghilliotti-ffs3-indecomposable.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python 3 exact integer arithmetic, Lean 4.36

### Summary
Answers David Yost's FFS3 question in §3 of the VADU 2018 report. Every convex realization is Minkowski indecomposable. Five affine dependence relations on the polar's quadrilateral facets are independent by a sign contradiction around a five-cycle.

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
This answers Yost’s question in Section 3 of the VADU report. A five-by-five minor has fixed nonzero sign for every convex realization. The face incidences and sign argument were independently checked against Figure 1, with exact Python and Lean certificates. The support-function proof extending this to all Minkowski summands is in proof.md. Open PR #842 addresses Eberhard’s different Section 4 question in this collection.

Local repository checks passed. No problem-specific machine verifier is registered.

Proof file at `submissions/solutions/ARXM-30037/artifacts/aghilliotti-ffs3-indecomposable/Certificate.lean`.

Credited contributor @aghilliotti.
~~~
