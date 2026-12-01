# [FORM-20781] Solution: Compute the sharp order-index across noncommutative inclines

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `89dbeb59a194a2c1e06ee62d639306cf53f7281a` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:51 UTC.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20781-sharp-order-index?expand=1&title=%5BFORM-20781%5D+Solution%3A+Compute+the+sharp+order-index+across+noncommutative+inclines&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20781%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20781%2Faghilliotti-sharp-noncommutative-order-index.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Python+3%2C+C%2B%2B20%0A%0A%23%23%23+Summary%0AAnswers+Han%E2%80%93Li+%C2%A75.+The+maximum+order-index+across+unital+noncommutative+inclines+is+exactly+n%28n%E2%88%921%29+for+n%E2%89%A52.+Lean+checks+both+the+universal+bound+and+an+attaining+incline.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AMerged+%231145+audits+the+commutative+baseline.+Lean+checks+the+exact+extremum+across+carriers.+Run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20781%2Fartifacts%2Faghilliotti-sharp-noncommutative-order-index%2FProof.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20781-sharp-order-index?expand=1&title=%5BFORM-20781%5D+Solution%3A+Compute+the+sharp+order-index+across+noncommutative+inclines) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/89dbeb59a194a2c1e06ee62d639306cf53f7281a/submissions/solutions/FORM-20781/aghilliotti-sharp-noncommutative-order-index.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:53 UTC.

## Title

~~~text
[FORM-20781] Solution: Compute the sharp order-index across noncommutative inclines
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20781
- **Submission file:** submissions/solutions/FORM-20781/aghilliotti-sharp-noncommutative-order-index.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36, Python 3, C++20

### Summary
Answers Han–Li §5. The maximum order-index across unital noncommutative inclines is exactly n(n−1) for n≥2. Lean checks both the universal bound and an attaining incline.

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
Merged #1145 audits the commutative baseline. Lean checks the exact extremum across carriers. Run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20781/artifacts/aghilliotti-sharp-noncommutative-order-index/Proof.lean`.

Credited contributor @aghilliotti.
~~~
