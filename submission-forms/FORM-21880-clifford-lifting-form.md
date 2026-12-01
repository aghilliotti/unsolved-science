# [FORM-21880] Solution: Exact criteria for ordered Clifford lifting

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `228428164a849d312631e2387f2de14ea95a1ca1` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:39 UTC.

[PR #1853](https://github.com/Okidoki9903/unsolved-science/pull/1853) audits Theorem 3 under source alias FORM-21756. This result answers the ordered factorization lifting question in §6.5.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21880-clifford-lifting?expand=1&title=%5BFORM-21880%5D+Solution%3A+Exact+criteria+for+ordered+Clifford+lifting&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21880%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21880%2Faghilliotti-clifford-lifting.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%2C+SymPy%0A%0A%23%23%23+Summary%0AFor+%C2%A76.5%2C+every+dual+part+lifts+a+prescribed+ordered+Clifford+factorization+uniquely+exactly+when+all+pairwise+grade-twisted+Sylvester+operators+are+invertible.+A+quotient+and+remainder+recursion+gives+exact+compatibility+for+arbitrary+dual+parts%2C+including+singular+systems.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Ordered+lifting+only.+Lean+proves+both+exact+criteria.+The+determinant+and+Clifford+identification+are+written.+From+repository+root+run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21880%2Fartifacts%2Faghilliotti-clifford-lifting%2FLift.lean%60.+The+exact+Python+replay+checks+56+systems.+%231853+concerns+alias+FORM-21756+Theorem+3.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21880-clifford-lifting?expand=1&title=%5BFORM-21880%5D+Solution%3A+Exact+criteria+for+ordered+Clifford+lifting) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/228428164a849d312631e2387f2de14ea95a1ca1/submissions/solutions/FORM-21880/aghilliotti-clifford-lifting.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:41 UTC.

## Title

~~~text
[FORM-21880] Solution: Exact criteria for ordered Clifford lifting
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21880
- **Submission file:** submissions/solutions/FORM-21880/aghilliotti-clifford-lifting.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib, SymPy

### Summary
For §6.5, every dual part lifts a prescribed ordered Clifford factorization uniquely exactly when all pairwise grade-twisted Sylvester operators are invertible. A quotient and remainder recursion gives exact compatibility for arbitrary dual parts, including singular systems.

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
From the artifact directory run `python3 verify.py`. Ordered lifting only. Lean proves both exact criteria. The determinant and Clifford identification are written. From repository root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-21880/artifacts/aghilliotti-clifford-lifting/Lift.lean`. The exact Python replay checks 56 systems. #1853 concerns alias FORM-21756 Theorem 3.

Credited contributor @aghilliotti.
~~~
