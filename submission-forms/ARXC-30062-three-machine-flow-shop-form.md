# [ARXC-30062] Solution: FPT three-machine flow-shop makespan

Fork head `09a5032375d194f14f07eb7d48659f35b0c80652` passed the merge replay against upstream `c863d427694e40e6b5414d61c59eab8ab6beb55d` at 2026-11-30 17:18 UTC.

[PR #1226](https://github.com/Okidoki9903/unsolved-science/pull/1226) is a merged reduction for Open Problem 6 on unit-time precedence scheduling on parallel machines. This result answers Open Problem 11 on three-machine flow shops.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30062-three-machine-flow-shop-formal?expand=1&title=%5BARXC-30062%5D+Solution%3A+FPT+three-machine+flow-shop+makespan&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30062%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30062%2Faghilliotti-three-machine-flow-shop.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Python+3%0A%0A%23%23%23+Summary%0AOP11+is+affirmative.+Positive+integral+F3+makespan+is+FPT+in+the+maximum+duration.+Zero+durations+use+endpoint+separation.+Jobs+%280%2C2%2C0%29%2C%281%2C0%2C1%29+take+3+with+endpoint+separation+and+2+with+interior+insertion.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ALean+audit+passed+on+2012+declarations.+exact_deadline_scan+has+linear+table+probes.+exact_minimization+uses+logarithmic+deadline+calls.+Python+supplies+effective+preprocessing.+Run+python3+verify.py.+Merged+%231226+%28head+f594b48762d6adf1d743a995c486769d188f2fed%2C+merge+5c278d95b914a1220fbfa46ad68b4254a48ade4e%29+is+the+separate+OP6+reduction.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30062-three-machine-flow-shop-formal?expand=1&title=%5BARXC-30062%5D+Solution%3A+FPT+three-machine+flow-shop+makespan) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/09a5032375d194f14f07eb7d48659f35b0c80652/submissions/solutions/ARXC-30062/aghilliotti-three-machine-flow-shop.json)

## Title

~~~text
[ARXC-30062] Solution: FPT three-machine flow-shop makespan
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXC-30062
- **Submission file:** submissions/solutions/ARXC-30062/aghilliotti-three-machine-flow-shop.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36, Python 3

### Summary
OP11 is affirmative. Positive integral F3 makespan is FPT in the maximum duration. Zero durations use endpoint separation. Jobs (0,2,0),(1,0,1) take 3 with endpoint separation and 2 with interior insertion.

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
Lean audit passed on 2012 declarations. exact_deadline_scan has linear table probes. exact_minimization uses logarithmic deadline calls. Python supplies effective preprocessing. Run python3 verify.py. Merged #1226 (head f594b48762d6adf1d743a995c486769d188f2fed, merge 5c278d95b914a1220fbfa46ad68b4254a48ade4e) is the separate OP6 reduction.

Credited contributor @aghilliotti.
~~~
