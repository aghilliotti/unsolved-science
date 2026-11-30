# [ARXC-30043] Solution: Classify Mesnager hyper-bentness for even m

**Ready for Dot.** Dot performs final review and opens the upstream PR.

The upstream PR-event checks passed locally for fork head `66f74ae635a58f280f67af4c809063bac6cb2ba4` against `6a5cde34f0385f11950df97b248020067cdaca9d`, including the changed Lean proofs and Lean self-tests. Dot handles final review and opening. The additional hosted full-repository Lean scan is still running. [Fork Lean run](https://github.com/aghilliotti/unsolved-science/actions/runs/46495487560)

[PR #1037](https://github.com/Okidoki9903/unsolved-science/pull/1037) audits ordinary bentness. [PR #513](https://github.com/Okidoki9903/unsolved-science/pull/513) records a finite dead end for ordinary bentness. This result answers the separate hyper-bentness question.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30043-hyperbent?expand=1&title=%5BARXC-30043%5D+Solution%3A+Classify+Mesnager+hyper-bentness+for+even+m&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30043%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30043%2Faghilliotti-even-mesnager-hyperbent.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Python+3%2C+NumPy%0A%0A%23%23%23+Summary%0AAnswers+Tang+et+al.+%C2%A75.+No+even-m+member+with+nonzero+coefficients+is+hyper-bent+for+m%E2%89%A54%2C+and+every+bent+member+at+m%3D2+is+hyper-bent.+An+explicit+unit+power+witnesses+every+obstruction.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Scope+is+%C2%A75+hyper-bentness.+%23513+and+%231037+concern+ordinary+bentness.+Lean+checks+the+main+obstruction+with+the+field+and+Gauss+inputs+in+the+manuscript.+Run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FARXC-30043%2Fartifacts%2Faghilliotti-even-mesnager-hyperbent%2FObstruction.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30043-hyperbent?expand=1&title=%5BARXC-30043%5D+Solution%3A+Classify+Mesnager+hyper-bentness+for+even+m) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/66f74ae635a58f280f67af4c809063bac6cb2ba4/submissions/solutions/ARXC-30043/aghilliotti-even-mesnager-hyperbent.json)

## Title

~~~text
[ARXC-30043] Solution: Classify Mesnager hyper-bentness for even m
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXC-30043
- **Submission file:** submissions/solutions/ARXC-30043/aghilliotti-even-mesnager-hyperbent.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36, Python 3, NumPy

### Summary
Answers Tang et al. §5. No even-m member with nonzero coefficients is hyper-bent for m≥4, and every bent member at m=2 is hyper-bent. An explicit unit power witnesses every obstruction.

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
From the artifact directory run `python3 verify.py`. Scope is §5 hyper-bentness. #513 and #1037 concern ordinary bentness. Lean checks the main obstruction with the field and Gauss inputs in the manuscript. Run `python tools/lean_check.py --require-compile submissions/solutions/ARXC-30043/artifacts/aghilliotti-even-mesnager-hyperbent/Obstruction.lean`.

Credited contributor @aghilliotti.
~~~
