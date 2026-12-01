# [FORM-20609] Solution: Equal lengths without a common round quotient manifold

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `68b9869beccbd15c5cd091462fc78ea239a77c5e` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:47 UTC.

[PR #1809](https://github.com/Okidoki9903/unsolved-science/pull/1809) audits the separate Question 1.15 and Theorem 1.16. This result answers Question 8.9 for common round quotient manifolds.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20609-spherical-common-quotient?expand=1&title=%5BFORM-20609%5D+Solution%3A+Equal+lengths+without+a+common+round+quotient+manifold&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20609%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20609%2Faghilliotti-spherical-common-quotient.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+Lauret%E2%80%93Linowitz+Q8.9+for+common+round+quotient+manifolds.+L%285%3B1%2C1%29+and+L%285%3B1%2C2%29+have+the+same+length+set+and+no+common+finite-degree+Riemannian+quotient+manifold.+Their+deck+groups+do+lie+in+a+finite+nonfree+group%2C+satisfying+the+subsequent+finite-index+condition+read+without+freeness.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20609%2Fartifacts%2Faghilliotti-spherical-common-quotient%2FOrders.lean%60.+Q8.9+uses+a+common+Riemannian+quotient+manifold.+A+finite+nonfree+overgroup+exists.+Credits+Cianci+for+lens+periods.+Lean+checks+the+algebraic+obstruction+and+residues+%2810+declarations%29.+Geometry+is+written.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20609-spherical-common-quotient?expand=1&title=%5BFORM-20609%5D+Solution%3A+Equal+lengths+without+a+common+round+quotient+manifold) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/68b9869beccbd15c5cd091462fc78ea239a77c5e/submissions/solutions/FORM-20609/aghilliotti-spherical-common-quotient.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:48 UTC.

## Title

~~~text
[FORM-20609] Solution: Equal lengths without a common round quotient manifold
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20609
- **Submission file:** submissions/solutions/FORM-20609/aghilliotti-spherical-common-quotient.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36

### Summary
Answers Lauret–Linowitz Q8.9 for common round quotient manifolds. L(5;1,1) and L(5;1,2) have the same length set and no common finite-degree Riemannian quotient manifold. Their deck groups do lie in a finite nonfree group, satisfying the subsequent finite-index condition read without freeness.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20609/artifacts/aghilliotti-spherical-common-quotient/Orders.lean`. Q8.9 uses a common Riemannian quotient manifold. A finite nonfree overgroup exists. Credits Cianci for lens periods. Lean checks the algebraic obstruction and residues (10 declarations). Geometry is written.

Credited contributor @aghilliotti.
~~~
