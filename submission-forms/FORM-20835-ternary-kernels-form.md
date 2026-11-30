# [FORM-20835] Solution: Characterize ternary adjacency-kernel bases by false-twin quotients

The upstream PR-event checks passed locally for fork head `2751268317932caeb2bcc36c15c3d68c3cd27d9d` against `91e56c477e44ed69c5e40ddc14d4a32284a687ff`, including the changed Lean proofs and Lean self-tests. GitHub blocked upstream PR creation with HTTP 403. The additional hosted full-repository Lean scan is still running. [Fork Lean run](https://github.com/aghilliotti/unsolved-science/actions/runs/46451180089)

[PR #1841](https://github.com/Okidoki9903/unsolved-science/pull/1841) specifies Problem 1.2 on the adjacency row space. This result answers the separate Problem 1.1 on ternary bases of the adjacency kernel.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20835-twin-kernels?expand=1&title=%5BFORM-20835%5D+Solution%3A+Characterize+ternary+adjacency-kernel+bases+by+false-twin+quotients&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20835%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20835%2Faghilliotti-ternary-kernels.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%2C+Python%0A%0A%23%23%23+Summary%0AFalse-twin+multiplicities+and+the+quotient+Graver+basis+characterize+ternary+adjacency-kernel+bases.+The+published+Graver+bound+gives+an+induced+subgraph+on+at+most+2%5Er%282r%2B1%29%5Er+vertices+that+preserves+the+answer+at+rank+r.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ALean+checks+the+graph+criterion+and+induced+truncation+from+a+primitive+bound.+The+manuscript+applies+that+bound+and+proves+the+degree-three+reduction.+From+the+repository+root+run+%60python+tools%2Flean_check.py+--require-compile+--changed+origin%2Fmain%60.+From+the+artifact+directory+run+%60python+verify.py%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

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
False-twin multiplicities and the quotient Graver basis characterize ternary adjacency-kernel bases. The published Graver bound gives an induced subgraph on at most 2^r(2r+1)^r vertices that preserves the answer at rank r.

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
Lean checks the graph criterion and induced truncation from a primitive bound. The manuscript applies that bound and proves the degree-three reduction. From the repository root run `python tools/lean_check.py --require-compile --changed origin/main`. From the artifact directory run `python verify.py`.

Credited contributor @aghilliotti.
~~~
