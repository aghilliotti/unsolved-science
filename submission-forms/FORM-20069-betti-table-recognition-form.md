# [FORM-20069] Solution: Decide realization of a graded Betti table

**Ready for Dot.** Dot performs final review and opens the upstream PR.

**Current-base revalidation underway.** Last checked on upstream `6a5cde34f0385f11950df97b248020067cdaca9d`. The exact head is being replayed on `4ea6462def0adb021fd4fa440a352d11fd530a3b`.

The upstream PR-event checks passed locally for fork head `ac452e86b6fcef7964fc5317ec6d7bcb6bdc79e9` against `6a5cde34f0385f11950df97b248020067cdaca9d`, including the changed Lean proofs and Lean self-tests. Dot handles final review and opening. The additional hosted full-repository Lean scan is still running. [Fork Lean run](https://github.com/aghilliotti/unsolved-science/actions/runs/46517642357)

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20069-betti-table-recognition?expand=1&title=%5BFORM-20069%5D+Solution%3A+Decide+realization+of+a+graded+Betti+table&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20069%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20069%2Faghilliotti-betti-table-recognition.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%2C+SymPy%0A%0A%23%23%23+Summary%0ADecides+Peeva%E2%80%93Stillman+Problem+8.1+for+any+finite+graded+Betti+table.+A+common+coordinate+flag+turns+the+rank-drop+height+conditions+into+Macaulay+matrices+at+Lazard%E2%80%99s+degree+bound.+Exact+Gr%C3%B6bner+unit-ideal+checks+on+their+full-rank+charts+decide+realizability.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AExact+solver+uses+Buchsbaum%E2%80%93Eisenbud%2C+projective+dimension+and+Lazard+%C2%A73.+Lean+checks+the+degree+span.+In+the+artifact+directory+run+%60python+verify.py%60+%28116+slices%2C+19+tables%29.+From+root+run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20069%2Fartifacts%2Faghilliotti-betti-table-recognition%2FBettiMacaulay.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20069-betti-table-recognition?expand=1&title=%5BFORM-20069%5D+Solution%3A+Decide+realization+of+a+graded+Betti+table) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/ac452e86b6fcef7964fc5317ec6d7bcb6bdc79e9/submissions/solutions/FORM-20069/aghilliotti-betti-table-recognition.json)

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
Decides Peeva–Stillman Problem 8.1 for any finite graded Betti table. A common coordinate flag turns the rank-drop height conditions into Macaulay matrices at Lazard’s degree bound. Exact Gröbner unit-ideal checks on their full-rank charts decide realizability.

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
Exact solver uses Buchsbaum–Eisenbud, projective dimension and Lazard §3. Lean checks the degree span. In the artifact directory run `python verify.py` (116 slices, 19 tables). From root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20069/artifacts/aghilliotti-betti-table-recognition/BettiMacaulay.lean`.

Credited contributor @aghilliotti.
~~~
