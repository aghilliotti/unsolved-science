# [FORM-20154] Count marked standard Young tableaux in Han’s Problem 6.2

[Open the GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20154-marked-tableaux-pfaffian?expand=1&title=%5BFORM-20154%5D+Count+marked+standard+Young+tableaux+in+Han%E2%80%99s+Problem+6.2)

Use the copy button on the description below and paste it into the GitHub form.

## Title

~~~text
[FORM-20154] Count marked standard Young tableaux in Han’s Problem 6.2
~~~

## Description

~~~markdown
<!-- Thanks for contributing! One contribution per PR keeps review fast. -->

## Contribution

- **Type:** solution
- **Problem:** FORM-20154
- **Submission file:** `submissions/solutions/FORM-20154/aghilliotti-marked-tableaux-pfaffian.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact integer and rational arithmetic

### Summary
Answers the marked-standard-tableau enumeration in Han's Problem 6.2 with a Pfaffian coefficient formula of order at most n+1. Marked tableaux can be counted in polynomial time without partition enumeration. The proof extends to any additive hook statistic, including the full hook-length distribution of the distinguished cell. An exact implementation agrees with independent tableau corner recursion for all n through 12.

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
This answers the first question in Problem 6.2 with a Pfaffian coefficient formula of order at most n+1 and an exact polynomial-time evaluation. The separate question about the multiplicative hook generating series remains open here. The proof gives the identity for every n using the beta-number hook identity and a discrete Pfaffian expansion. Run python verify.py --max-n 12 from the artifact directory to compare with independent corner recursion. The general identity is presented as an algebraic proof for maintainer review.

Local repository checks passed. No problem-specific machine verifier is registered.

Proof file at `submissions/solutions/FORM-20154/artifacts/aghilliotti-marked-tableaux-pfaffian/SOLUTION.md`.

Credited contributor @aghilliotti.
~~~
