# [FORM-20223] Solution: Solve Pell equations in cyclic refinements

**Current-base revalidation underway.** Upstream [PR #2404](https://github.com/Okidoki9903/unsolved-science/pull/2404) changed the submission schema, catalog and verification workflow at `6a5cde34`. Checks against `82dd7acb` are historical. The exact packets remain available. Dot should open a packet once its [manifest status](dot-manifest.json) returns to READY FOR DOT.

**Ready for Dot.** Dot performs final review and opens the upstream PR.

Fork head `4082776c4b1818a9fe1edfcfcdd80dab30faa300` passed the merge replay against upstream `82dd7acb7e1ef3edb005567ecf5ba890182bf8f3` at 2026-11-30 18:32 UTC.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20223-cyclic-pell-solver?expand=1&title=%5BFORM-20223%5D+Solution%3A+Solve+Pell+equations+in+cyclic+refinements&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20223%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20223%2Faghilliotti-cyclic-pell.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%2C+Python%2C+SymPy%2C+mpmath%0A%0A%23%23%23+Summary%0AThe+manuscript+gives+a+terminating+algorithm+that+decides+solvability+and+parameterizes+all+Pell+solutions+over+each+integral+cyclic+refinement+in+Open+Problem+20.+Lean+verifies+the+inverse+Fourier+divisibility+step%2C+residue+invariance+and+an+explicit+case+where+local+solutions+fail+joint+integrality.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ASOLUTION.md+gives+global+termination.+Supplemental+Lean+checks+cyclic+residue+assembly.+From+root+run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20223%2Fartifacts%2F%2A%2F%2A.lean%60.+Run+%60python+verify.py%60+in+that+artifact+directory+for+eight+exact+fixtures+and+a+6%2C561-pair+exhaustive+box.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20223-cyclic-pell-solver?expand=1&title=%5BFORM-20223%5D+Solution%3A+Solve+Pell+equations+in+cyclic+refinements) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/4082776c4b1818a9fe1edfcfcdd80dab30faa300/submissions/solutions/FORM-20223/aghilliotti-cyclic-pell.json)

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
