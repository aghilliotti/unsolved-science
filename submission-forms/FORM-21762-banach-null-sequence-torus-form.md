# [FORM-21762] Solution: Real ℓ₂ answers Gabriyelyan’s Problem 2.10 negatively

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `2cf2dadb9ca77e946205dcb106558f9166a5aba8` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:27 UTC.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21762-banach-null-sequence-torus?expand=1&title=%5BFORM-21762%5D+Solution%3A+Real+%E2%84%93%E2%82%82+answers+Gabriyelyan%E2%80%99s+Problem+2.10+negatively&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21762%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21762%2Faghilliotti-banach-null-sequence-torus.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AReal+%E2%84%93%E2%82%82+does+not+embed+in+the+uniform+null-sequence+torus.+Gabriyelyan%E2%80%99s+2013+Corollary+1.29+and+the+sentence+after+Problem+7.12+identify+this+as+a+counterexample+to+his+2012+Problem+2.10.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21762%2Fartifacts%2Faghilliotti-banach-null-sequence-torus%2FTorus.lean%60.+Lean+checks+the+exact+%E2%84%93%E2%82%82+obstruction.+Cor.+1.29+is+a+published+input.+The+2012+full+text+was+inaccessible.+The+author+explicitly+links+the+implication+to+P2.10+in+his+2013+follow-up.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21762-banach-null-sequence-torus?expand=1&title=%5BFORM-21762%5D+Solution%3A+Real+%E2%84%93%E2%82%82+answers+Gabriyelyan%E2%80%99s+Problem+2.10+negatively) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/2cf2dadb9ca77e946205dcb106558f9166a5aba8/submissions/solutions/FORM-21762/aghilliotti-banach-null-sequence-torus.json)



[PR #2954](https://github.com/Okidoki9903/unsolved-science/pull/2954) audits finite character tests and cites a theorem for locally compact groups. This counterexample uses the non-locally-compact group ℓ₂.

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:28 UTC.

## Title

~~~text
[FORM-21762] Solution: Real ℓ₂ answers Gabriyelyan’s Problem 2.10 negatively
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21762
- **Submission file:** submissions/solutions/FORM-21762/aghilliotti-banach-null-sequence-torus.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36

### Summary
Real ℓ₂ does not embed in the uniform null-sequence torus. Gabriyelyan’s 2013 Corollary 1.29 and the sentence after Problem 7.12 identify this as a counterexample to his 2012 Problem 2.10.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21762/artifacts/aghilliotti-banach-null-sequence-torus/Torus.lean`. Lean checks the exact ℓ₂ obstruction. Cor. 1.29 is a published input. The 2012 full text was inaccessible. The author explicitly links the implication to P2.10 in his 2013 follow-up.

Credited contributor @aghilliotti.
~~~
