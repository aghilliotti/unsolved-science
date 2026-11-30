# [ARXC-30050] Solution: Determine the sharp P-gadget sizes in Gutin–Kim Conjecture 3.1

**Fork verification is pending.** [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46360519934).

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30050-p-gadget-minima?expand=1&title=%5BARXC-30050%5D+Solution%3A+Determine+the+sharp+P-gadget+sizes+in+Gutin%E2%80%93Kim+Conjecture+3.1&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30050%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXC-30050%2Faghilliotti-p-gadget-minima.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0ADetermines+the+sharp+vertex+and+edge+minima+in+Gutin+and+Kim%E2%80%99s+Conjecture+3.1.+The+XP-gadget+is+optimal+for+all+port+counts+under+the+intended+no-four-deletion+condition.+Under+the+printed+empty-remainder+exception%2C+the+single+exception+is+four+ports%2C+for+which+the+minima+are+4+vertices+and+6+edges.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+the+repository+Lean+checker+on+PrintedFourPortException.lean%2C+PortVertexBound.lean+and+BipartiteCompression.lean+in+the+artifact+directory.+Lean+checks+the+literal+K4+exception+and+two+general+bounds.+proof.md+gives+the+Tutte%E2%80%93Berge+reduction+and+attainment.+PR+%23616+addresses+Conjecture+5.4.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0AThe+branch+includes+the+showcase+feed+regenerated+for+this+submission.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30050-p-gadget-minima?expand=1&title=%5BARXC-30050%5D+Solution%3A+Determine+the+sharp+P-gadget+sizes+in+Gutin%E2%80%93Kim+Conjecture+3.1) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/8ace6dc57e48a949d084d4ccaa7f1aeb56522993/submissions/solutions/ARXC-30050/aghilliotti-p-gadget-minima.json)

## Title

~~~text
[ARXC-30050] Solution: Determine the sharp P-gadget sizes in Gutin–Kim Conjecture 3.1
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXC-30050
- **Submission file:** `submissions/solutions/ARXC-30050/aghilliotti-p-gadget-minima.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
Determines the sharp vertex and edge minima in Gutin and Kim’s Conjecture 3.1. The XP-gadget is optimal for all port counts under the intended no-four-deletion condition. Under the printed empty-remainder exception, the single exception is four ports, for which the minima are 4 vertices and 6 edges.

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
Run the repository Lean checker on PrintedFourPortException.lean, PortVertexBound.lean and BipartiteCompression.lean in the artifact directory. Lean checks the literal K4 exception and two general bounds. proof.md gives the Tutte–Berge reduction and attainment. PR #616 addresses Conjecture 5.4. Repository checks passed. This problem has no registered verifier.

The branch includes the showcase feed regenerated for this submission.

Credited contributor @aghilliotti.
~~~
