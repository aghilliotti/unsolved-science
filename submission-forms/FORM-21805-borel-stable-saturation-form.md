# [FORM-21805] Solution: Borel classification of the structurally stable saturation

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `e502c06d78fbc85a99433c3be398da736e8cc36e` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:33 UTC.

[PR #1853](https://github.com/Okidoki9903/unsolved-science/pull/1853) audits Cantor-minimal conjugacy in Question 1.6. This result answers the separate smooth structural-stability saturation Question 1.5.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21805-borel-stable-saturation?expand=1&title=%5BFORM-21805%5D+Solution%3A+Borel+classification+of+the+structurally+stable+saturation&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21805%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21805%2Faghilliotti-borel-stable-saturation.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AForeman%27s+Question+1.5+has+an+affirmative+answer.+For+every+fixed+compact+smooth+manifold%2C+the+diffeomorphisms+topologically+conjugate+to+a+structurally+stable+diffeomorphism+form+a+Borel+set%2C+and+equality+on+the+natural+numbers+classifies+them+up+to+conjugacy+by+homeomorphisms.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ALean+classifies+the+exact+selected-witness+saturation+using+Kechris%E2%80%99s+closed-subgroup+quotient+theorem.+%231853+concerns+Cantor-minimal+Question+1.6.+From+repository+root+run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21805%2Fartifacts%2Faghilliotti-borel-stable-saturation%2FStableSaturation.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21805-borel-stable-saturation?expand=1&title=%5BFORM-21805%5D+Solution%3A+Borel+classification+of+the+structurally+stable+saturation) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/e502c06d78fbc85a99433c3be398da736e8cc36e/submissions/solutions/FORM-21805/aghilliotti-borel-stable-saturation.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:35 UTC.

## Title

~~~text
[FORM-21805] Solution: Borel classification of the structurally stable saturation
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21805
- **Submission file:** submissions/solutions/FORM-21805/aghilliotti-borel-stable-saturation.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib

### Summary
Foreman's Question 1.5 has an affirmative answer. For every fixed compact smooth manifold, the diffeomorphisms topologically conjugate to a structurally stable diffeomorphism form a Borel set, and equality on the natural numbers classifies them up to conjugacy by homeomorphisms.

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
Lean classifies the exact selected-witness saturation using Kechris’s closed-subgroup quotient theorem. #1853 concerns Cantor-minimal Question 1.6. From repository root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-21805/artifacts/aghilliotti-borel-stable-saturation/StableSaturation.lean`.

Credited contributor @aghilliotti.
~~~
