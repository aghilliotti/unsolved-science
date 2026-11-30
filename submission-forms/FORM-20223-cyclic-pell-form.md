# [FORM-20223] Solution: Solve Pell equations in cyclic refinements

**Proof-scope review hold.** The finite reconstruction checks and Lean verification support the algorithm. Verification of termination for all allowed inputs is pending.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/4082776c4b1818a9fe1edfcfcdd80dab30faa300) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/4082776c4b1818a9fe1edfcfcdd80dab30faa300/submissions/solutions/FORM-20223/aghilliotti-cyclic-pell.json)

## Title

~~~text
[FORM-20223] Solution: Solve Pell equations in cyclic refinements
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20223
- **Submission file:** submissions/solutions/FORM-20223/aghilliotti-cyclic-pell.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib, Python, SymPy, mpmath

### Summary
The manuscript gives a terminating algorithm that decides solvability and parameterizes all Pell solutions over each integral cyclic refinement in Open Problem 20. Lean verifies the inverse Fourier divisibility step, residue invariance and an explicit case where local solutions fail joint integrality.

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
SOLUTION.md gives global termination. Supplemental Lean checks cyclic residue assembly. From root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20223/artifacts/*/*.lean`. Run `python verify.py` in that artifact directory for eight exact fixtures and a 6,561-pair exhaustive box.

Credited contributor @aghilliotti.
~~~
