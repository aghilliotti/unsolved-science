# [FORM-20096] Solution: A nonnilpotent Fibonacci element in characteristic two

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The upstream PR-event checks passed locally for fork head `b6820ee1732ce39c2447e580d4552dd3adf444a3` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:27 UTC, including the changed Lean proofs and Lean self-tests.



**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20096-fibonacci-hull?expand=1&title=%5BFORM-20096%5D+Solution%3A+A+nonnilpotent+Fibonacci+element+in+characteristic+two&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20096%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20096%2Faghilliotti-fibonacci-hull.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AThe+intended+Fibonacci+hull+has+a+fixed+nonnilpotent+element+in+characteristic+two.+The+literal+2007+display+defines+a+nilpotent+hull.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20096%2Fartifacts%2Faghilliotti-fibonacci-hull%2FFibonacciCycle.lean%60.+Lean+proves+the+all-depth+derivative+recurrence.+Run+%60python3+verify.py%60+in+the+artifact+directory+for+the+exact+seed.+The+quotient+is+from+%5BPetrogradsky%E2%80%93Shestakov%2C+%C2%A77%5D%28https%3A%2F%2Fdoi.org%2F10.5802%2Fjolt.731%29.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20096-fibonacci-hull?expand=1&title=%5BFORM-20096%5D+Solution%3A+A+nonnilpotent+Fibonacci+element+in+characteristic+two) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/b6820ee1732ce39c2447e580d4552dd3adf444a3/submissions/solutions/FORM-20096/aghilliotti-fibonacci-hull.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:28 UTC.

## Title

~~~text
[FORM-20096] Solution: A nonnilpotent Fibonacci element in characteristic two
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20096
- **Submission file:** submissions/solutions/FORM-20096/aghilliotti-fibonacci-hull.json
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact, Lean 4.36

### Summary
The intended Fibonacci hull has a fixed nonnilpotent element in characteristic two. The literal 2007 display defines a nilpotent hull.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20096/artifacts/aghilliotti-fibonacci-hull/FibonacciCycle.lean`. Lean proves the all-depth derivative recurrence. Run `python3 verify.py` in the artifact directory for the exact seed. The quotient is from [Petrogradsky–Shestakov, §7](https://doi.org/10.5802/jolt.731).

Credited contributor @aghilliotti.
~~~
