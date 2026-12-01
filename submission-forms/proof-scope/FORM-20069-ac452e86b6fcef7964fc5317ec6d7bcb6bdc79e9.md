# [FORM-20069] Solution: Decide realization of a graded Betti table

**Proof-scope review hold.** The current record identifies a Markdown manuscript as its proof. Under upstream’s machine-checked solution credit rule this head would earn 0 solution points. Verify the full theorem against a qualifying proof or registered verifier before requesting solution credit. [Credit rule](https://github.com/Okidoki9903/unsolved-science/commit/86a8b86c).

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/ac452e86b6fcef7964fc5317ec6d7bcb6bdc79e9) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/ac452e86b6fcef7964fc5317ec6d7bcb6bdc79e9/submissions/solutions/FORM-20069/aghilliotti-betti-table-recognition.json)

## Title

~~~text
[FORM-20069] Solution: Decide realization of a graded Betti table
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20069
- **Submission file:** submissions/solutions/FORM-20069/aghilliotti-betti-table-recognition.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib, SymPy

### Summary
Decides Peeva–Stillman Problem 8.1 for any finite graded Betti table. A common coordinate flag turns the rank-drop height conditions into Macaulay matrices at Lazard’s degree bound. Exact Gröbner unit-ideal checks on their full-rank charts decide realizability.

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
Exact solver uses Buchsbaum–Eisenbud, projective dimension and Lazard §3. Lean checks the degree span. In the artifact directory run `python verify.py` (116 slices, 19 tables). From root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20069/artifacts/aghilliotti-betti-table-recognition/BettiMacaulay.lean`.

Credited contributor @aghilliotti.
~~~
