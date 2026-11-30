# [MATH-10162] Certify the 499-triangle bound for every single-line replacement

[Open the upstream PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/math-10162-kobon-40-single-replacement?expand=1&title=%5BMATH-10162%5D+Certify+the+499-triangle+bound+for+every+single-line+replacement)

The link selects the branch and fills the title. In GitHub’s form, paste the description below using the code block’s copy button. If the title field is empty, copy the title too.

## Title

~~~text
[MATH-10162] Certify the 499-triangle bound for every single-line replacement
~~~

## Description

~~~markdown
<!-- Thanks for contributing! One contribution per PR keeps review fast. -->

## Contribution

- **Type:** reduction
- **Problem:** MATH-10162
- **Submission file:** `submissions/solutions/MATH-10162/aghilliotti-kobon-40-single-replacement.json`
- **Models / engines used:** GPT-6.2 Sol (medium), C++17 with GMP exact rational arithmetic, Python exact geometry

### Summary
An exact sweep proves that replacing any one line of King's 40-line, 499-triangle arrangement cannot increase its triangle count. The check covers all real replacement lines, including concurrent, vertical and parallel cases, and reduces the local search to finite slope and intercept classes.

## Checklist (all PRs)

- [x] The file was created with `python tools/unsolved.py submit-init` or `graveyard-add`, or follows `submissions/README.md` exactly.
- [x] `python tools/unsolved.py check <my file>` passes locally.
- [x] I only used my public GitHub handle (no real name, email or other personal data).
- [x] I read the problem's brief (`python tools/unsolved.py brief <ID>`) and its known dead ends.
- [x] This PR does not modify `verifiers/`, `tools/`, `scripts/`, `schemas/` or `.github/` (or I explain why below).

### Solution / milestone
- [ ] The verifier input is in `payload` (or a `.json` `artifact_file`) and the registered verifier accepts it.
- [ ] For a `solution`: the verifier reports `record_status: new_record` (when it tracks records), or I explain why the claim solves the open problem.
- [ ] For a `milestone`: the result meets the milestone's stated criteria.
- [ ] I did not exploit an underspecified definition (anti-loophole rule). If I found one, I filed a spec audit instead.

### Spec audit
- [ ] `spec_issue.loophole` shows a concrete way to satisfy the current wording without solving the problem.
- [ ] `spec_issue.proposed_fix` gives exact replacement wording or an extra check.

### Reduction
- [x] `reduction.argument` is complete enough for a maintainer to check step by step.

### Dead end
- [ ] `reason` gives the exact mathematical, physical or empirical reason the approach fails, with a reference if possible.

## Notes for the maintainer
The finite rational sweep covers all 40 possible deletions in King’s published arrangement, including critical slopes, parallel lines and vertical lines. Each deletion has maximum 499. The bundle includes the pinned numerical input, offline reproduction, row-by-row counts and independent small-case checks. This is a local optimality result; the global 40-line maximum remains open.

Credited contributor: @aghilliotti.
~~~
