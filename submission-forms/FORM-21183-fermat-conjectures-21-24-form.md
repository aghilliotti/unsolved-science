# [FORM-21183] Classify Coman’s four Fermat conjectures under both congruence conventions

[Open the GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21183-classify-fermat-conjectures?expand=1&title=%5BFORM-21183%5D+Classify+Coman%E2%80%99s+four+Fermat+conjectures+under+both+congruence+conventions)

Use the copy button on the description below and paste it into the GitHub form.

## Title

~~~text
[FORM-21183] Classify Coman’s four Fermat conjectures under both congruence conventions
~~~

## Description

~~~markdown
<!-- Thanks for contributing! One contribution per PR keeps review fast. -->

## Contribution

- **Type:** solution
- **Problem:** FORM-21183
- **Submission file:** `submissions/solutions/FORM-21183/aghilliotti-fermat-conjectures-21-24.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36.0, Mathlib v4.36.0

### Summary
Resolves Conjectures 21–24 of Coman's 2013 collection under both Fermat pseudoprime conventions. For the unshifted test a^n ≡ a used by the source examples, Conjectures 21–23 hold and both bases in Conjecture 24 work exactly when k is not 1 modulo p. For the exponent-minus-one test, 21 and 23 each have one exception, 22 holds, and 24 excludes residues 0, 1 and 2. Lean verifies both classifications and the examples that distinguish the conventions.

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
The original examples use the congruence a^n ≡ a modulo n even for noncoprime bases. Under that convention Conjectures 21–23 hold for all the stated inputs, and Conjecture 24 holds exactly when k is not 1 modulo p. The same proof package separately classifies the four statements under the alternative exponent-minus-one definition. An independent exact audit checked the source examples. Reproduce the universal classifications with python tools/lean_check.py --require-compile on the listed file. Earlier PR #668 concerns Conjecture 19, a different statement in the book.

Local repository checks passed. No problem-specific machine verifier is registered.

Proof file at `submissions/solutions/FORM-21183/artifacts/aghilliotti-fermat-conjectures-21-24/ShiftedFermat.lean`.

Credited contributor @aghilliotti.
~~~
