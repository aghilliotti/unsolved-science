# [FORM-20959] Solution: Classify fixed-order Euler–Sombor extremizers

**Ready for Dot.** Dot performs final review and opens the upstream PR.

The upstream PR-event checks passed locally for fork head `2f65bfeaca96d598604d00789be0e9e307bab007` against upstream `f8185e6d29cb04fcdabb3b56cc13a294324db6eb`, including the changed Lean proofs and Lean self-tests.

Official single-entry verification and comparison passed on upstream `f8185e6d29cb04fcdabb3b56cc13a294324db6eb` at 2026-12-01 02:29 UTC. Hosted fork checks unavailable. GitHub rejected both workflow dispatches because Actions is disabled on the fork. Local checks passed on the exact upstream comparison.

[PR #769](https://github.com/Okidoki9903/unsolved-science/pull/769) gives a reduction for Problem 5.2 on trees of fixed independence number. This result answers Problem 5.1 for unicyclic and bicyclic graphs of fixed domination number.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20959-ordered-sombor-family?expand=1&title=%5BFORM-20959%5D+Solution%3A+Classify+fixed-order+Euler%E2%80%93Sombor+extremizers&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20959%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20959%2Faghilliotti-sombor-extremizers.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Python+exact+arithmetic%0A%0A%23%23%23+Summary%0A%0AFor+Problem+5.1+at+fixed+order+and+ordinary+domination+number%2C+a+pruned+state+recurrence+gives+both+Euler+Sombor+extrema+and+every+tied+graph+up+to+isomorphism%2C+for+both+unicyclic+and+bicyclic+graphs.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+prior+work+reviewed.%0A-+%5Bx%5D+Submission+and+artifacts+only.%0A%0A%23%23%23+Solution+%2F+milestone%0A%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Uses+the+source+graph+and+domination+definitions.%0A%0A%23%23+Notes+for+the+maintainer%0A%0A%60python3+tools%2Flean_check.py+--require-compile+--sandbox+--require-kernel-recheck+submissions%2Fsolutions%2FFORM-20959%2Fartifacts%2Faghilliotti-sombor-extremizers%2FProof.lean%60%0A%0AThe+earlier+%60submit%2Fform-20959-sombor-extremizers%60+branch+and+preliminary+reductions+remain+held.+Merged+%23769+treats+Problem+5.2.+Separate+credit+depends+on+maintainer+scope+review.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20959-ordered-sombor-family?expand=1&title=%5BFORM-20959%5D+Solution%3A+Classify+fixed-order+Euler%E2%80%93Sombor+extremizers) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/2f65bfeaca96d598604d00789be0e9e307bab007/submissions/solutions/FORM-20959/aghilliotti-sombor-extremizers.json)

## Title

~~~text
[FORM-20959] Solution: Classify fixed-order Euler–Sombor extremizers
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20959
- **Submission file:** submissions/solutions/FORM-20959/aghilliotti-sombor-extremizers.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36, Python exact arithmetic

### Summary

For Problem 5.1 at fixed order and ordinary domination number, a pruned state recurrence gives both Euler Sombor extrema and every tied graph up to isomorphism, for both unicyclic and bicyclic graphs.

## Checklist (all PRs)

- [x] Submission layout follows repository rules.
- [x] Local CLI and PR-diff checks passed.
- [x] Public handle only.
- [x] Artifacts stay in the problem folder.
- [x] Problem brief and prior work reviewed.
- [x] Submission and artifacts only.

### Solution / milestone

- [x] Solves the named source question.
- [x] Uses the source graph and domination definitions.

## Notes for the maintainer

`python3 tools/lean_check.py --require-compile --sandbox --require-kernel-recheck submissions/solutions/FORM-20959/artifacts/aghilliotti-sombor-extremizers/Proof.lean`

The earlier `submit/form-20959-sombor-extremizers` branch and preliminary reductions remain held. Merged #769 treats Problem 5.2. Separate credit depends on maintainer scope review.

Credited contributor @aghilliotti.
~~~
