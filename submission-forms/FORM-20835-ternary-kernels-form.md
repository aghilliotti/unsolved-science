# [FORM-20835] Solution: Characterize ternary adjacency-kernel bases by false-twin quotients

**Current-base revalidation underway.** Upstream [PR #2404](https://github.com/Okidoki9903/unsolved-science/pull/2404) changed the submission schema, catalog and verification workflow at `6a5cde34`. Checks against `82dd7acb` are historical. The exact packets remain available. Dot should open a packet once its [manifest status](dot-manifest.json) returns to READY FOR DOT.

**Ready for Dot.** Dot performs final review and opens the upstream PR.

Fork head `2751268317932caeb2bcc36c15c3d68c3cd27d9d` passed the merge replay against upstream `82dd7acb7e1ef3edb005567ecf5ba890182bf8f3` at 2026-11-30 18:32 UTC.

[PR #2262](https://github.com/Okidoki9903/unsolved-science/pull/2262) answers the row-space Problem 1.2 under the same catalog ID. This result answers the adjacency-kernel Problem 1.1. Separate credit is subject to the repository’s whole-ID rule.

[PR #1841](https://github.com/Okidoki9903/unsolved-science/pull/1841) specifies Problem 1.2 on the adjacency row space. This result answers the separate Problem 1.1 on ternary bases of the adjacency kernel.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20835-twin-kernels?expand=1&title=%5BFORM-20835%5D+Solution%3A+Characterize+ternary+adjacency-kernel+bases+by+false-twin+quotients&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20835%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20835%2Faghilliotti-ternary-kernels.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%2C+Python%0A%0A%23%23%23+Summary%0AFor+Problem+1.1%2C+false-twin+multiplicities+and+the+quotient+Graver+basis+characterize+ternary+adjacency-kernel+bases.+The+published+Graver+bound+gives+an+induced+subgraph+of+at+most+2%5Er%282r%2B1%29%5Er+vertices+that+preserves+the+answer+at+rank+r.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AEarlier+PR+%232262+concerns+Problem+1.2+%28row+space%29.+We+solve+Problem+1.1+%28nullspace%29.+The+first+verified+solution+for+this+catalog+ID+gets+credit.+Lean+checks+the+graph+criterion+and+induced+truncation+from+a+primitive+bound.+The+manuscript+applies+that+bound+and+proves+the+degree-three+reduction.+From+root+run+%60python+tools%2Flean_check.py+--require-compile+--changed+origin%2Fmain%60.+From+artifacts+run+%60python+verify.py%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20835-twin-kernels?expand=1&title=%5BFORM-20835%5D+Solution%3A+Characterize+ternary+adjacency-kernel+bases+by+false-twin+quotients) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/2751268317932caeb2bcc36c15c3d68c3cd27d9d/submissions/solutions/FORM-20835/aghilliotti-ternary-kernels.json)

## Title

~~~text
[FORM-20835] Solution: Characterize ternary adjacency-kernel bases by false-twin quotients
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20835
- **Submission file:** submissions/solutions/FORM-20835/aghilliotti-ternary-kernels.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib, Python

### Summary
For Problem 1.1, false-twin multiplicities and the quotient Graver basis characterize ternary adjacency-kernel bases. The published Graver bound gives an induced subgraph of at most 2^r(2r+1)^r vertices that preserves the answer at rank r.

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
Earlier PR #2262 concerns Problem 1.2 (row space). We solve Problem 1.1 (nullspace). The first verified solution for this catalog ID gets credit. Lean checks the graph criterion and induced truncation from a primitive bound. The manuscript applies that bound and proves the degree-three reduction. From root run `python tools/lean_check.py --require-compile --changed origin/main`. From artifacts run `python verify.py`.

Credited contributor @aghilliotti.
~~~
