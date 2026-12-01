# [FORM-21137] Solution: Rational gap masses do not force a polynomial Julia set

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The upstream PR-event checks passed locally for fork head `813853db00401f0a250720243a94ad810ca0d0d5` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:21 UTC, including the changed Lean proofs and Lean self-tests.



[PR #1539](https://github.com/Okidoki9903/unsolved-science/pull/1539) is a closed, unmerged specification audit of Problem 3. This result answers the separate Problem 9.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21137-rational-gap-julia-obstruction?expand=1&title=%5BFORM-21137%5D+Solution%3A+Rational+gap+masses+do+not+force+a+polynomial+Julia+set&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21137%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21137%2Faghilliotti-rational-gap-julia-obstruction.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36+and+Mathlib%0A%0A%23%23%23+Summary%0AAn+explicit+dyadic+comb+gives+a+regular+nonpolar+real+compact+set+with+rational+equilibrium+masses+at+every+gap+and+no+nonlinear+polynomial+preimage+presentation.+This+answers+both+yes-or-no+questions+in+Alpan%E2%80%93Goncharov+Problem+9+negatively.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21137%2Fartifacts%2Faghilliotti-rational-gap-julia-obstruction%2FGapObstruction.lean%60.+For+DRNA+%C2%A73+Problem+9%2C+Lean+checks+both+exclusions+from+the+cited+inverse+comb+correspondence+and+Green+pullback.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21137-rational-gap-julia-obstruction?expand=1&title=%5BFORM-21137%5D+Solution%3A+Rational+gap+masses+do+not+force+a+polynomial+Julia+set) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/813853db00401f0a250720243a94ad810ca0d0d5/submissions/solutions/FORM-21137/aghilliotti-rational-gap-julia-obstruction.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:23 UTC.

## Title

~~~text
[FORM-21137] Solution: Rational gap masses do not force a polynomial Julia set
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21137
- **Submission file:** submissions/solutions/FORM-21137/aghilliotti-rational-gap-julia-obstruction.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36 and Mathlib

### Summary
An explicit dyadic comb gives a regular nonpolar real compact set with rational equilibrium masses at every gap and no nonlinear polynomial preimage presentation. This answers both yes-or-no questions in Alpan–Goncharov Problem 9 negatively.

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
Run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21137/artifacts/aghilliotti-rational-gap-julia-obstruction/GapObstruction.lean`. For DRNA §3 Problem 9, Lean checks both exclusions from the cited inverse comb correspondence and Green pullback.

Credited contributor @aghilliotti.
~~~
