# [FORM-21885] Solution: An exact three-negative-step sum for Hill operators

**Fork verification is pending.** [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46382928612).

[PR #1860](https://github.com/Okidoki9903/unsolved-science/pull/1860) audits Proposition 3(a). This result answers Question 6 on the three-negative-step coefficient.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21885-hill-walk-cancellation?expand=1&title=%5BFORM-21885%5D+Solution%3A+An+exact+three-negative-step+sum+for+Hill+operators&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21885%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21885%2Faghilliotti-hill-walk-cancellation.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AAnswers+Djakov+and+Mityagin%27s+Question+6+with+an+exact+closed+form+and+sharp+asymptotic+for+the+signed+three-negative-step+walk+coefficient+B3%282m%2B1%29.+The+proposed+lower+bound+fails+for+every+positive+constant.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AIndependent+review+checked+source+%C2%A76+Question+6.+PR+%231860+addresses+Proposition+3%28a%29.+See+proof.md+for+the+full+derivation+and+asymptotic.+HillWalks.lean+checks+the+algebra+and+convolution+cancellation.+Run+python3+verify.py+in+the+artifact+directory+for+exact+walk+checks+by+enumeration+and+rational+dynamic+programming.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21885-hill-walk-cancellation?expand=1&title=%5BFORM-21885%5D+Solution%3A+An+exact+three-negative-step+sum+for+Hill+operators) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/eee21f83f02c19969010482912d725f79984306d/submissions/solutions/FORM-21885/aghilliotti-hill-walk-cancellation.json)

## Title

~~~text
[FORM-21885] Solution: An exact three-negative-step sum for Hill operators
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21885
- **Submission file:** submissions/solutions/FORM-21885/aghilliotti-hill-walk-cancellation.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Python exact

### Summary
Answers Djakov and Mityagin's Question 6 with an exact closed form and sharp asymptotic for the signed three-negative-step walk coefficient B3(2m+1). The proposed lower bound fails for every positive constant.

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

## Notes for the maintainer
Independent review checked source §6 Question 6. PR #1860 addresses Proposition 3(a). See proof.md for the full derivation and asymptotic. HillWalks.lean checks the algebra and convolution cancellation. Run python3 verify.py in the artifact directory for exact walk checks by enumeration and rational dynamic programming. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
