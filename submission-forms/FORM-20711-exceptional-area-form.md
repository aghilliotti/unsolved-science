# [FORM-20711] Solution: Conjecture 2: exceptional area grows superlinearly

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `425f5b6afeedd2b24c0c204018e265505cf0e905` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:40 UTC.

[PR #1840](https://github.com/Okidoki9903/unsolved-science/pull/1840) audits the separate Question 1. This result disproves Conjecture 2 on whole-plane exceptional area.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20711-exceptional-area?expand=1&title=%5BFORM-20711%5D+Solution%3A+Conjecture+2%3A+exceptional+area+grows+superlinearly&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20711%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20711%2Faghilliotti-exceptional-area.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AConjecture+2+is+false.+For+cubic+coordinate+gaps+and+the+series+1+%2B+exp%28z1%29%2C+every+exceptional+set+for+the+whole-plane+Erd%C5%91s%E2%80%93Macintyre+relation+has+area+divided+by+r+tending+to+infinity.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20711%2Fartifacts%2Faghilliotti-exceptional-area%2FExceptionalSlabs.lean%60.+Lean+verifies+the+two-term+witness+and+forced+strip+area.+The+manuscript+adds+full+support+and+all+dimensions.+%231840+addresses+Question+1.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20711-exceptional-area?expand=1&title=%5BFORM-20711%5D+Solution%3A+Conjecture+2%3A+exceptional+area+grows+superlinearly) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/425f5b6afeedd2b24c0c204018e265505cf0e905/submissions/solutions/FORM-20711/aghilliotti-exceptional-area.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:42 UTC.

## Title

~~~text
[FORM-20711] Solution: Conjecture 2: exceptional area grows superlinearly
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20711
- **Submission file:** submissions/solutions/FORM-20711/aghilliotti-exceptional-area.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
Conjecture 2 is false. For cubic coordinate gaps and the series 1 + exp(z1), every exceptional set for the whole-plane Erdős–Macintyre relation has area divided by r tending to infinity.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20711/artifacts/aghilliotti-exceptional-area/ExceptionalSlabs.lean`. Lean verifies the two-term witness and forced strip area. The manuscript adds full support and all dimensions. #1840 addresses Question 1.

Credited contributor @aghilliotti.
~~~
