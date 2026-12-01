# [FORM-20125] Solution: No uniform stopping time in a proper affine attracting basin

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `92c209fc0e2162af123cb8836965b6b04864fb57` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:50 UTC.

[PR #1151](https://github.com/Okidoki9903/unsolved-science/pull/1151) audits the paper-level catalog entry. This result disproves the uniform bound in the affine setting of Question 2.14.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20125-thick-attracting-basin?expand=1&title=%5BFORM-20125%5D+Solution%3A+No+uniform+stopping+time+in+a+proper+affine+attracting+basin&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20125%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20125%2Faghilliotti-thick-attracting-basin.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AForn%C3%A6ss%E2%80%93Sibony+Question+2.14+has+no+uniform+bound+in+its+affine+setting.+A+quadratic+polynomial+automorphism+of+C%C2%B3+has+a+proper+attracting+basin+with+nonempty+boundary+and+arbitrarily+long+orbit+segments+whose+Euclidean+distances+from+both+the+boundary+and+the+attracting+point+exceed+1%2F8.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFor+Question+2.14+the+Lean+theorem+certifies+the+two+strict+Euclidean+distances+to+the+fixed+point+and+actual+basin+frontier+at+%CE%B4%3D1%2F8.+The+example+extends+the+source%27s+H%C3%A9non+form.+From+root+run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20125%2Fartifacts%2Faghilliotti-thick-attracting-basin%2FThickBasin.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20125-thick-attracting-basin?expand=1&title=%5BFORM-20125%5D+Solution%3A+No+uniform+stopping+time+in+a+proper+affine+attracting+basin) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/92c209fc0e2162af123cb8836965b6b04864fb57/submissions/solutions/FORM-20125/aghilliotti-thick-attracting-basin.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:52 UTC.

## Title

~~~text
[FORM-20125] Solution: No uniform stopping time in a proper affine attracting basin
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20125
- **Submission file:** submissions/solutions/FORM-20125/aghilliotti-thick-attracting-basin.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib

### Summary
Fornæss–Sibony Question 2.14 has no uniform bound in its affine setting. A quadratic polynomial automorphism of C³ has a proper attracting basin with nonempty boundary and arbitrarily long orbit segments whose Euclidean distances from both the boundary and the attracting point exceed 1/8.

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
For Question 2.14 the Lean theorem certifies the two strict Euclidean distances to the fixed point and actual basin frontier at δ=1/8. The example extends the source's Hénon form. From root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20125/artifacts/aghilliotti-thick-attracting-basin/ThickBasin.lean`.

Credited contributor @aghilliotti.
~~~
