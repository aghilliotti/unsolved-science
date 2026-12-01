# [FORM-21548] Reduction: Reduce the clique partition to cover ratio to finite linear programs

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The upstream PR-event checks passed locally for fork head `3766a224745f8a06db6aaf1c5751f83136c6ae8d` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`, including the changed Lean proofs and Lean self-tests.

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:25 UTC. Hosted fork checks unavailable. GitHub rejected both workflow dispatches because Actions is disabled on the fork. Local checks passed on the exact upstream comparison.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21548-clique-partition-ratio-reduction?expand=1&title=%5BFORM-21548%5D+Reduction%3A+Reduce+the+clique+partition+to+cover+ratio+to+finite+linear+programs&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+reduction%0A-+%2A%2AProblem%3A%2A%2A+FORM-21548%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21548%2Faghilliotti-clique-partition-ratio-reduction.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Python+exact%2C+Lean+4.36%2C+Mathlib+4.36%0A%0A%23%23%23+Summary%0AFinite+LPs+approximate+the+optimal+ratio.+The+strict+endpoint+is+attained+and+the+lower+bound+improves+from+1%2F64+to+1%2F56.+The+exact+constant+remains+open.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Reduction%0A-+%5Bx%5D+Reduction+argument+is+checkable.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py%60+in+the+artifact+directory+and+%60python3+tools%2Flean_check.py+--require-compile+--changed+origin%2Fmain%60+at+repo+root.+Lean+checks+arithmetic.+REDUCTION.md+and+ENDPOINT.md+give+the+written+proofs.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21548-clique-partition-ratio-reduction?expand=1&title=%5BFORM-21548%5D+Reduction%3A+Reduce+the+clique+partition+to+cover+ratio+to+finite+linear+programs) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/3766a224745f8a06db6aaf1c5751f83136c6ae8d/submissions/solutions/FORM-21548/aghilliotti-clique-partition-ratio-reduction.json)

## Title

~~~text
[FORM-21548] Reduction: Reduce the clique partition to cover ratio to finite linear programs
~~~

## Description

~~~markdown
## Contribution

- **Type:** reduction
- **Problem:** FORM-21548
- **Submission file:** submissions/solutions/FORM-21548/aghilliotti-clique-partition-ratio-reduction.json
- **Models / engines used:** GPT-6.2 Sol, Python exact, Lean 4.36, Mathlib 4.36

### Summary
Finite LPs approximate the optimal ratio. The strict endpoint is attained and the lower bound improves from 1/64 to 1/56. The exact constant remains open.

## Checklist (all PRs)
- [x] Submission layout follows repository rules.
- [x] Local CLI and PR-diff checks passed.
- [x] Public handle only.
- [x] Artifacts stay in the problem folder.
- [x] Problem brief and known dead ends reviewed.
- [x] Verifiers, tools, scripts, schemas and workflows unchanged.

### Reduction
- [x] Reduction argument is checkable.

## Notes for the maintainer
Run `python3 verify.py` in the artifact directory and `python3 tools/lean_check.py --require-compile --changed origin/main` at repo root. Lean checks arithmetic. REDUCTION.md and ENDPOINT.md give the written proofs.

Credited contributor @aghilliotti.
~~~
