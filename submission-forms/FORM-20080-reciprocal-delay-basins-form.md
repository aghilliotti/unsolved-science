# [FORM-20080] Solution: Open Problem 4.8.1: exact reciprocal-delay basins

**Proof-scope review hold.** The current record identifies a Markdown manuscript as its proof. Under upstream’s machine-checked solution credit rule this head would earn 0 solution points. Verify the full theorem against a qualifying proof or registered verifier before requesting solution credit. [Credit rule](https://github.com/Okidoki9903/unsolved-science/commit/86a8b86c).

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/7e60f24d8b1b09cea35deb4f31c8d7967739b6de) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/7e60f24d8b1b09cea35deb4f31c8d7967739b6de/submissions/solutions/FORM-20080/aghilliotti-reciprocal-delay-basins.json)

## Title

~~~text
[FORM-20080] Solution: Open Problem 4.8.1: exact reciprocal-delay basins
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20080
- **Submission file:** submissions/solutions/FORM-20080/aghilliotti-reciprocal-delay-basins.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
For Kulenović and Ladas's Open Problem 4.8.1, a geometric-error series gives the phase-specific basin of every prescribed periodic solution of the two-delay reciprocal recurrence. The construction parametrizes the entire basin by one freely chosen normalized history per delay residue class.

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
From the artifact directory run `python3 verify.py`. From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20080/artifacts/aghilliotti-reciprocal-delay-basins/ReciprocalBasin.lean`. Lean checks normalized limits and basin scaling. Merged spec audit #1993 recommends archiving the card. Scope is printed Open Problem 4.8.1.

Credited contributor @aghilliotti.
~~~
