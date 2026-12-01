# [FORM-20080] Solution: Open Problem 4.8.1: exact reciprocal-delay basins

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `7e60f24d8b1b09cea35deb4f31c8d7967739b6de` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:46 UTC.

Credit requires maintainer review of the named open problem under this catalog ID.

[PR #1993](https://github.com/Okidoki9903/unsolved-science/pull/1993) audits the monograph-level entry and recommends archiving it. The catalog remains open, and this result answers Kulenović–Ladas Open Problem 4.8.1 on printed p. 64.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20080-reciprocal-delay-basins?expand=1&title=%5BFORM-20080%5D+Solution%3A+Open+Problem+4.8.1%3A+exact+reciprocal-delay+basins&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20080%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20080%2Faghilliotti-reciprocal-delay-basins.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AFor+Kulenovi%C4%87+and+Ladas%27s+Open+Problem+4.8.1%2C+a+geometric-error+series+gives+the+phase-specific+basin+of+every+prescribed+periodic+solution+of+the+two-delay+reciprocal+recurrence.+The+construction+parametrizes+the+entire+basin+by+one+freely+chosen+normalized+history+per+delay+residue+class.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+From+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20080%2Fartifacts%2Faghilliotti-reciprocal-delay-basins%2FReciprocalBasin.lean%60.+Lean+checks+normalized+limits+and+basin+scaling.+Merged+spec+audit+%231993+recommends+archiving+the+card.+Scope+is+printed+Open+Problem+4.8.1.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20080-reciprocal-delay-basins?expand=1&title=%5BFORM-20080%5D+Solution%3A+Open+Problem+4.8.1%3A+exact+reciprocal-delay+basins) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/7e60f24d8b1b09cea35deb4f31c8d7967739b6de/submissions/solutions/FORM-20080/aghilliotti-reciprocal-delay-basins.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:48 UTC.

## Title

~~~text
[FORM-20080] Solution: Open Problem 4.8.1: exact reciprocal-delay basins
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20080
- **Submission file:** submissions/solutions/FORM-20080/aghilliotti-reciprocal-delay-basins.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
For Kulenović and Ladas's Open Problem 4.8.1, a geometric-error series gives the phase-specific basin of every prescribed periodic solution of the two-delay reciprocal recurrence. The construction parametrizes the entire basin by one freely chosen normalized history per delay residue class.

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
From the artifact directory run `python3 verify.py`. From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20080/artifacts/aghilliotti-reciprocal-delay-basins/ReciprocalBasin.lean`. Lean checks normalized limits and basin scaling. Merged spec audit #1993 recommends archiving the card. Scope is printed Open Problem 4.8.1.

Credited contributor @aghilliotti.
~~~
