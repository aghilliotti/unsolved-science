# [FORM-21914] Solution: Every decimal permuted-square orbit from N ≥ 10 reaches 18

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `3598a8a493dbf353afab85873d069aa4c9588f50` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:55 UTC.

[PR #779](https://github.com/Okidoki9903/unsolved-science/pull/779) is a merged specification audit correcting the proposed two-digit descent argument. This result proves convergence for the exact decimal map.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21914-permuted-square?expand=1&title=%5BFORM-21914%5D+Solution%3A+Every+decimal+permuted-square+orbit+from+N+%E2%89%A5+10+reaches+18&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21914%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21914%2Faghilliotti-permuted-square.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36.0%0A%0A%23%23%23+Summary%0A%0AProves+Fortes%E2%80%99s+Conjectures+1+and+2+for+the+exact+decimal+square%E2%80%93sort%E2%80%93subtract%E2%80%93digit-sum+map.+Every+N+%E2%89%A5+10+reaches+the+fixed+point+18.+Borrow+counting+and+a+modulo-16%2F5+argument+exclude+both+lower+sinks.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AReplay+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21914%2Fartifacts%2Faghilliotti-permuted-square%2FPermutedSquare.lean%60.+Lean+proves+convergence+of+the+source+map.+%23779+documents+the+prior+specification+gap.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21914-permuted-square?expand=1&title=%5BFORM-21914%5D+Solution%3A+Every+decimal+permuted-square+orbit+from+N+%E2%89%A5+10+reaches+18) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/3598a8a493dbf353afab85873d069aa4c9588f50/submissions/solutions/FORM-21914/aghilliotti-permuted-square.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:57 UTC.

## Title

~~~text
[FORM-21914] Solution: Every decimal permuted-square orbit from N ≥ 10 reaches 18
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21914
- **Submission file:** submissions/solutions/FORM-21914/aghilliotti-permuted-square.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36.0

### Summary

Proves Fortes’s Conjectures 1 and 2 for the exact decimal square–sort–subtract–digit-sum map. Every N ≥ 10 reaches the fixed point 18. Borrow counting and a modulo-16/5 argument exclude both lower sinks.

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
Replay `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21914/artifacts/aghilliotti-permuted-square/PermutedSquare.lean`. Lean proves convergence of the source map. #779 documents the prior specification gap.

Credited contributor @aghilliotti.
~~~
