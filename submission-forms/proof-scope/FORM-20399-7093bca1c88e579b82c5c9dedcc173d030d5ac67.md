# [FORM-20399] Solution: Classify monotone support counts of nonnegative matrix powers

**Proof-scope review hold.** The artifact verifies the criterion from certified residue data. Verification of the unconditional cutoff construction is pending.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/7093bca1c88e579b82c5c9dedcc173d030d5ac67) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/7093bca1c88e579b82c5c9dedcc173d030d5ac67/submissions/solutions/FORM-20399/aghilliotti-monotone-support-counts.json)

## Title

~~~text
[FORM-20399] Solution: Classify monotone support counts of nonnegative matrix powers
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20399
- **Submission file:** submissions/solutions/FORM-20399/aghilliotti-monotone-support-counts.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib, Python exact

### Summary
Zhan's Problem 23 is decided for all square nonnegative sign patterns by a finite transient check and a rational identity obtained from strongly connected component residues. Recognition is coNP-complete. The same characterization and complexity hold for the nonincreasing variant.

## Checklist (all PRs)
- [x] Submission layout follows repository rules.
- [x] Local CLI and PR-diff checks passed.
- [x] Public handle only.
- [x] Artifacts stay in the problem folder.
- [x] Problem brief and known dead ends reviewed.
- [x] Verifiers, tools, scripts, schemas and workflows unchanged.

### Solution / milestone
- [x] Solves the named source question.
- [x] Anti-loophole rule followed.
- No registered verifier. Manual statement review.

## Notes for the maintainer
Written cutoff, CRT and coNP proof. Lean checks matrix support and the criterion given tail residues. Run from root `python tools/lean_check.py --require-compile submissions/solutions/FORM-20399/artifacts/aghilliotti-monotone-support-counts/SupportCount.lean`. From the artifact directory run `python verify.py` (531 graphs, 170 formulas, late descent).

Credited contributor @aghilliotti.
~~~
