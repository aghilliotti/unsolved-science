# [FORM-21940] Solution: Decide just touching from invariant digit lattices

[PR #1860](https://github.com/Okidoki9903/unsolved-science/pull/1860) audits the known scalar digit theorem. This result treats the matrix-class criterion and the coordinatewise-gcd counterexample.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21940-invariant-subspaces-for-jtcs-reviewed?expand=1&title=%5BFORM-21940%5D+Solution%3A+Decide+just+touching+from+invariant+digit+lattices&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21940%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21940%2Faghilliotti-invariant-subspaces-for-jtcs.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AGives+an+invariant-subspace+test+for+when+a+digit+system+is+just+touching+in+the+source%27s+matrix+class+and+an+elementary+diagonal+counterexample+to+sufficiency+of+coordinatewise+gcd+one.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+proof+derives+a+polynomial-bit-time+test+from+Lagarias-Wang.+The+diagonal+counterexample+generates+the+full+grid+and+has+overlap+area+two+with+its+unit+translate.+With+SymPy%2C+run+python3+verify.py+to+compare+against+exact+carry-state+reachability+on+55+digit+systems%2C+including+a+genuinely+two-dimensional+invariant-subspace+obstruction.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21940-invariant-subspaces-for-jtcs-reviewed?expand=1&title=%5BFORM-21940%5D+Solution%3A+Decide+just+touching+from+invariant+digit+lattices) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/803042bd44f27c23386de644acdbfd5cfcf5767f/submissions/solutions/FORM-21940/aghilliotti-invariant-subspaces-for-jtcs.json)

## Title

~~~text
[FORM-21940] Solution: Decide just touching from invariant digit lattices
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21940
- **Submission file:** submissions/solutions/FORM-21940/aghilliotti-invariant-subspaces-for-jtcs.json
- **Models / engines used:** GPT-6.2 Sol

### Summary
Gives an invariant-subspace test for when a digit system is just touching in the source's matrix class and an elementary diagonal counterexample to sufficiency of coordinatewise gcd one.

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

## Notes for the maintainer
The proof derives a polynomial-bit-time test from Lagarias-Wang. The diagonal counterexample generates the full grid and has overlap area two with its unit translate. With SymPy, run python3 verify.py to compare against exact carry-state reachability on 55 digit systems, including a genuinely two-dimensional invariant-subspace obstruction.

Credited contributor @aghilliotti.
~~~
