# [FORM-20069] Solution: Decide realization of a graded Betti table

**Current-base revalidation underway.** Upstream [PR #2404](https://github.com/Okidoki9903/unsolved-science/pull/2404) changed the submission schema, catalog and verification workflow at `6a5cde34`. Checks against `82dd7acb` are historical. The exact packets remain available. Dot should open a packet once its [manifest status](dot-manifest.json) returns to READY FOR DOT.

**Ready for Dot.** Dot performs final review and opens the upstream PR.

Fork head `479e1694b67cdc9d3dba76a6cae3843ad7ddc3e6` passed the merge replay against upstream `82dd7acb7e1ef3edb005567ecf5ba890182bf8f3` at 2026-11-30 18:54 UTC.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20069-betti-table-recognition?expand=1&title=%5BFORM-20069%5D+Solution%3A+Decide+realization+of+a+graded+Betti+table&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20069%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20069%2Faghilliotti-betti-table-recognition.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%2C+SymPy%0A%0A%23%23%23+Summary%0AProblem+8.1+has+an+exact+algorithm+for+any+finite+graded+Betti+table.+A+simultaneous+coordinate+flag+reduces+each+necessary+determinantal+height+condition+to+a+finite+Macaulay+matrix+at+the+sharp+uniform+degree+i%28D-1%29%2B1.+Gr%C3%B6bner+unit-ideal+tests+on+its+full-rank+charts+decide+realizability.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AWritten+proof+and+exact+solver.+Lean+checks+the+Macaulay+span+and+sharpness.+Prior+constructibility+methods+credited.+In+the+artifact+directory+run+%60python+verify.py%60+%28116+slices%2C+19+tables%29.+From+root+run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20069%2Fartifacts%2Faghilliotti-betti-table-recognition%2FBettiMacaulay.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20069-betti-table-recognition?expand=1&title=%5BFORM-20069%5D+Solution%3A+Decide+realization+of+a+graded+Betti+table) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/479e1694b67cdc9d3dba76a6cae3843ad7ddc3e6/submissions/solutions/FORM-20069/aghilliotti-betti-table-recognition.json)

## Title

~~~text
[FORM-20069] Solution: Decide realization of a graded Betti table
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20069
- **Submission file:** submissions/solutions/FORM-20069/aghilliotti-betti-table-recognition.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib, SymPy

### Summary
Problem 8.1 has an exact algorithm for any finite graded Betti table. A simultaneous coordinate flag reduces each necessary determinantal height condition to a finite Macaulay matrix at the sharp uniform degree i(D-1)+1. Gröbner unit-ideal tests on its full-rank charts decide realizability.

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
Written proof and exact solver. Lean checks the Macaulay span and sharpness. Prior constructibility methods credited. In the artifact directory run `python verify.py` (116 slices, 19 tables). From root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20069/artifacts/aghilliotti-betti-table-recognition/BettiMacaulay.lean`.

Credited contributor @aghilliotti.
~~~
