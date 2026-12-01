# [FORM-20784] Solution: Refute the adjoint identity over unrestricted inclines

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `fe84fac94bda73d925779867544a3b0f40ee9a04` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:59 UTC.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20784-incline-adjoint?expand=1&title=%5BFORM-20784%5D+Solution%3A+Refute+the+adjoint+identity+over+unrestricted+inclines&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20784%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20784%2Faghilliotti-noncommutative-adjoint.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Python+3%0A%0A%23%23%23+Summary%0AResolves+Zhou+and+Tan%27s+unrestricted+question+on+p.+313+by+a+Lean-checked+3-by-3+counterexample.+The+written+proof+characterizes+commutativity+by+the+identity+in+every+fixed+order+at+least+three.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+manuscript+gives+Zhou%E2%80%93Tan%27s+unrestricted+p.+313+question+and+explains+Duan%27s+earlier+scope.+Lean+checks+the+incline+axioms%2C+dominance+and+discrepancy.+Run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20784%2Fartifacts%2Faghilliotti-noncommutative-adjoint%2FProof.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20784-incline-adjoint?expand=1&title=%5BFORM-20784%5D+Solution%3A+Refute+the+adjoint+identity+over+unrestricted+inclines) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/fe84fac94bda73d925779867544a3b0f40ee9a04/submissions/solutions/FORM-20784/aghilliotti-noncommutative-adjoint.json)

[PR #2863](https://github.com/Okidoki9903/unsolved-science/pull/2863) audits the commutative case. Zhou–Tan’s question on p. 313 allows unrestricted inclines, and the counterexample has products `ab ≠ ba`.

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 01:00 UTC.

## Title

~~~text
[FORM-20784] Solution: Refute the adjoint identity over unrestricted inclines
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20784
- **Submission file:** submissions/solutions/FORM-20784/aghilliotti-noncommutative-adjoint.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36, Python 3

### Summary
Resolves Zhou and Tan's unrestricted question on p. 313 by a Lean-checked 3-by-3 counterexample. The written proof characterizes commutativity by the identity in every fixed order at least three.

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
The manuscript gives Zhou–Tan's unrestricted p. 313 question and explains Duan's earlier scope. Lean checks the incline axioms, dominance and discrepancy. Run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20784/artifacts/aghilliotti-noncommutative-adjoint/Proof.lean`.

Credited contributor @aghilliotti.
~~~
