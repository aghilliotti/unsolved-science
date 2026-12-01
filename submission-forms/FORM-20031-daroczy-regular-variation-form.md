# [FORM-20031] Solution: Nonunique regularly varying Daróczy solutions

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `318ddb6247d09651dfe05efd228481df6d713c7b` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:46 UTC.

[PR #815](https://github.com/Okidoki9903/unsolved-science/pull/815) audits the separate Schröder equation. This result answers the §6 uniqueness question for Daróczy’s equation.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20031-daroczy-regular-variation?expand=1&title=%5BFORM-20031%5D+Solution%3A+Nonunique+regularly+varying+Dar%C3%B3czy+solutions&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20031%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20031%2Faghilliotti-daroczy-regular-variation.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AA+positive+continuous+solution+of+Dar%C3%B3czy%E2%80%99s+equation+is+regularly+varying+of+index+%E2%88%921%2C+while+its+rescaled+values+x+f%28x%29+have+subsequential+limits+1+and+3.+This+answers+Baron+and+Jarczyk%E2%80%99s+%C2%A76+uniqueness+question+in+the+negative.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20031%2Fartifacts%2Faghilliotti-daroczy-regular-variation%2FRegularVariation.lean%60.+Baron%E2%80%93Jarczyk+%C2%A76+p.22.+Lean+proves+the+whole+regular-variation+counterexample.+%23815+studies+other+equations.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20031-daroczy-regular-variation?expand=1&title=%5BFORM-20031%5D+Solution%3A+Nonunique+regularly+varying+Dar%C3%B3czy+solutions) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/318ddb6247d09651dfe05efd228481df6d713c7b/submissions/solutions/FORM-20031/aghilliotti-daroczy-regular-variation.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:47 UTC.

## Title

~~~text
[FORM-20031] Solution: Nonunique regularly varying Daróczy solutions
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20031
- **Submission file:** submissions/solutions/FORM-20031/aghilliotti-daroczy-regular-variation.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
A positive continuous solution of Daróczy’s equation is regularly varying of index −1, while its rescaled values x f(x) have subsequential limits 1 and 3. This answers Baron and Jarczyk’s §6 uniqueness question in the negative.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20031/artifacts/aghilliotti-daroczy-regular-variation/RegularVariation.lean`. Baron–Jarczyk §6 p.22. Lean proves the whole regular-variation counterexample. #815 studies other equations.

Credited contributor @aghilliotti.
~~~
