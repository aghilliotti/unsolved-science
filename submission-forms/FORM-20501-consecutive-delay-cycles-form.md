# [FORM-20501] Solution: Convergence with consecutive delays

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `27ec4dc5cc4698d5124d24cf88bd0446c39cebef` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:27 UTC.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20501-consecutive-delay-cycles?expand=1&title=%5BFORM-20501%5D+Solution%3A+Convergence+with+consecutive+delays&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20501%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20501%2Faghilliotti-consecutive-delay-cycles.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AProves+Ladas%E2%80%93Lugo%E2%80%93Palladino+Conjecture+2.+Every+positive+trajectory+converges+to+one+positive+solution+of+period+dividing+k%2B3.+Lean+checks+the+exact+recurrence+theorem+given+the+published+analytic+descent+step.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20501%2Fartifacts%2Faghilliotti-consecutive-delay-cycles%2FCycles.lean%60.+PROOF.md+applies+Attouch%E2%80%93Bolte%E2%80%93Svaiter%2C+Theorem+2.9.+Lean+checks+the+recurrence%2C+its+descent+estimates+and+the+periodic+limit+conditional+on+that+step.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20501-consecutive-delay-cycles?expand=1&title=%5BFORM-20501%5D+Solution%3A+Convergence+with+consecutive+delays) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/27ec4dc5cc4698d5124d24cf88bd0446c39cebef/submissions/solutions/FORM-20501/aghilliotti-consecutive-delay-cycles.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:28 UTC.

## Title

~~~text
[FORM-20501] Solution: Convergence with consecutive delays
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20501
- **Submission file:** submissions/solutions/FORM-20501/aghilliotti-consecutive-delay-cycles.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36.0

### Summary
Proves Ladas–Lugo–Palladino Conjecture 2. Every positive trajectory converges to one positive solution of period dividing k+3. Lean checks the exact recurrence theorem given the published analytic descent step.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20501/artifacts/aghilliotti-consecutive-delay-cycles/Cycles.lean`. PROOF.md applies Attouch–Bolte–Svaiter, Theorem 2.9. Lean checks the recurrence, its descent estimates and the periodic limit conditional on that step.

Credited contributor @aghilliotti.
~~~
