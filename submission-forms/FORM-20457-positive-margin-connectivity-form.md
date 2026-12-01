# [FORM-20457] Solution: Characterize basic-move connectivity with positive margins

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The upstream PR-event checks passed locally for fork head `24b81dd380cc6846ada1e7c952d535b815e14e6b` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:22 UTC, including the changed Lean proofs and Lean self-tests.



**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20457-positive-margin-connectivity-reviewed?expand=1&title=%5BFORM-20457%5D+Solution%3A+Characterize+basic-move+connectivity+with+positive+margins&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20457%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20457%2Faghilliotti-positive-margin-connectivity.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AYoshida%E2%80%99s+Problem+4.+Positive+finite+capacities+give+a+chordal+bipartite+criterion.+Unbounded+tables+admit+exact+padded-cycle+probes+and+a+sharp+I%2BJ%E2%88%923+cutoff.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py+--verify%60+in+artifacts+and+%60python3+tools%2Flean_check.py+--require-compile+--changed+origin%2Fmain%60+from+the+repo+root.+Lean+checks+the+reductions.+SOLUTION.md+proves+the+cycle+inputs+and+sharpness.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20457-positive-margin-connectivity-reviewed?expand=1&title=%5BFORM-20457%5D+Solution%3A+Characterize+basic-move+connectivity+with+positive+margins) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/24b81dd380cc6846ada1e7c952d535b815e14e6b/submissions/solutions/FORM-20457/aghilliotti-positive-margin-connectivity.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:23 UTC.

## Title

~~~text
[FORM-20457] Solution: Characterize basic-move connectivity with positive margins
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20457
- **Submission file:** submissions/solutions/FORM-20457/aghilliotti-positive-margin-connectivity.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36, Python exact

### Summary
Yoshida’s Problem 4. Positive finite capacities give a chordal bipartite criterion. Unbounded tables admit exact padded-cycle probes and a sharp I+J−3 cutoff.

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
Run `python3 verify.py --verify` in artifacts and `python3 tools/lean_check.py --require-compile --changed origin/main` from the repo root. Lean checks the reductions. SOLUTION.md proves the cycle inputs and sharpness.

Credited contributor @aghilliotti.
~~~
