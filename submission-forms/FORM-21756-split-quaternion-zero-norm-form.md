# [FORM-21756] Solution: Classify zero-norm split-quaternion factorizations

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `be0123b1db1c4aa15bcf9c374a86d3db7556a6b0` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:39 UTC.

Source alias FORM-21880 covers the separate §6.5 ordered factorization lifting question.

[PR #1853](https://github.com/Okidoki9903/unsolved-science/pull/1853) audits Theorem 3. This result answers split-quaternion Remark 2 with the original leading coefficient fixed on the left.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21756-fixed-leading-split-quaternion?expand=1&title=%5BFORM-21756%5D+Solution%3A+Classify+zero-norm+split-quaternion+factorizations&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21756%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21756%2Faghilliotti-split-quaternion-zero-norm.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AIn+the+split-quaternion+case+of+Remark+2%2C+a+zero-norm+polynomial+factors+with+its+original+leading+coefficient+on+the+left+exactly+when+every+coefficient+image+lies+in+the+leading+image.+An+exact+quadratic+obstruction+corrects+the+claimed+universal+existence+under+this+convention.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARemark+2+and+Definition+2%2C+split+quaternions+only.+Lean+checks+the+all-degree+iff+and+a+quadratic+obstruction+to+the+printed+2020+existence+claim.+%231853+concerns+Theorem+3+and+FORM-21880+concerns+ordered+lifting.+From+repository+root+run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21756%2Fartifacts%2Faghilliotti-split-quaternion-zero-norm%2FSplitFactorization.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21756-fixed-leading-split-quaternion?expand=1&title=%5BFORM-21756%5D+Solution%3A+Classify+zero-norm+split-quaternion+factorizations) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/be0123b1db1c4aa15bcf9c374a86d3db7556a6b0/submissions/solutions/FORM-21756/aghilliotti-split-quaternion-zero-norm.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:41 UTC.

## Title

~~~text
[FORM-21756] Solution: Classify zero-norm split-quaternion factorizations
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21756
- **Submission file:** submissions/solutions/FORM-21756/aghilliotti-split-quaternion-zero-norm.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib

### Summary
In the split-quaternion case of Remark 2, a zero-norm polynomial factors with its original leading coefficient on the left exactly when every coefficient image lies in the leading image. An exact quadratic obstruction corrects the claimed universal existence under this convention.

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
Remark 2 and Definition 2, split quaternions only. Lean checks the all-degree iff and a quadratic obstruction to the printed 2020 existence claim. #1853 concerns Theorem 3 and FORM-21880 concerns ordered lifting. From repository root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-21756/artifacts/aghilliotti-split-quaternion-zero-norm/SplitFactorization.lean`.

Credited contributor @aghilliotti.
~~~
