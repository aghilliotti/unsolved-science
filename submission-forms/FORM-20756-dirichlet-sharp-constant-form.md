# [FORM-20756] Solution: Disprove Skaskiv and Zadorozhna’s sharp constant conjecture

**Fork verification is pending.** [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46360528748).

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20756-dirichlet-sharp-constant?expand=1&title=%5BFORM-20756%5D+Solution%3A+Disprove+Skaskiv+and+Zadorozhna%E2%80%99s+sharp+constant+conjecture&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20756%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20756%2Faghilliotti-dirichlet-sharp-constant.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36.0%2C+Mathlib+v4.36.0%0A%0A%23%23%23+Summary%0ARefutes+Skaskiv+and+Zadorozhna%27s+Conjecture+2.+A+concrete+absolutely+convergent+Dirichlet+series+satisfies+the+printed+hypotheses+with+proposed+threshold+%CF%84%3D1.+For+t%3E6+it+reverses+the+conjectural+estimate+at+c%3D5%2F4.+Lean+checks+the+counterexample%2C+counting-function+limit%2C+and+exact+analytic+bounds.+The+written+proof+obtains+the+exact+threshold+c%3E3%2F2+for+the+example+and+a+one-parameter+family.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repository+root+run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20756%2Fartifacts%2Faghilliotti-dirichlet-sharp-constant%2FCounterexample.lean%60.+Lean+checks+%CF%84%3D1+and+failure+at+c%3D5%2F4+for+t%3E6.+SOLUTION.md+proves+the+exact+threshold+3%2F2+for+the+example+and+a+family.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0AThe+branch+includes+the+showcase+feed+regenerated+for+this+submission.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20756-dirichlet-sharp-constant?expand=1&title=%5BFORM-20756%5D+Solution%3A+Disprove+Skaskiv+and+Zadorozhna%E2%80%99s+sharp+constant+conjecture) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/e46c340248726cfd227780b605025de2ffead4ac/submissions/solutions/FORM-20756/aghilliotti-dirichlet-sharp-constant.json)

## Title

~~~text
[FORM-20756] Solution: Disprove Skaskiv and Zadorozhna’s sharp constant conjecture
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20756
- **Submission file:** `submissions/solutions/FORM-20756/aghilliotti-dirichlet-sharp-constant.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36.0, Mathlib v4.36.0

### Summary
Refutes Skaskiv and Zadorozhna's Conjecture 2. A concrete absolutely convergent Dirichlet series satisfies the printed hypotheses with proposed threshold τ=1. For t>6 it reverses the conjectural estimate at c=5/4. Lean checks the counterexample, counting-function limit, and exact analytic bounds. The written proof obtains the exact threshold c>3/2 for the example and a one-parameter family.

## Checklist (all PRs)

- [x] The file was created with `python tools/unsolved.py submit-init` or `graveyard-add`, or follows `submissions/README.md` exactly.
- [x] `python tools/unsolved.py check <my file>` passes locally.
- [x] I only used my public GitHub handle (no real name, email or other personal data).
- [x] Scripts, proofs and evidence live under `submissions/solutions/<ID>/artifacts/` or `submissions/graveyard/<ID>/artifacts/` (never a top-level `artifacts/` folder).
- [x] I read the problem's brief (`python tools/unsolved.py brief <ID>`) and its known dead ends.
- [x] This PR does not modify `verifiers/`, `tools/`, `scripts/`, `schemas/` or `.github/` (or I explain why below).

### Solution / milestone
- [x] For a `solution`: the verifier reports `record_status: new_record` (when it tracks records), or I explain why the claim solves the open problem.
- [x] I did not exploit an underspecified definition (anti-loophole rule). If I found one, I filed a spec audit instead.

## Notes for the maintainer
From the repository root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20756/artifacts/aghilliotti-dirichlet-sharp-constant/Counterexample.lean`. Lean checks τ=1 and failure at c=5/4 for t>6. SOLUTION.md proves the exact threshold 3/2 for the example and a family. Repository checks passed. This problem has no registered verifier.

The branch includes the showcase feed regenerated for this submission.

Credited contributor @aghilliotti.
~~~
