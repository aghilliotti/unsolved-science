# [ARXM-30037] Solution: Prove Minkowski indecomposability of every FFS3 realization

**Fork verification is pending.** [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46360519144).

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30037-ffs3-indecomposable?expand=1&title=%5BARXM-30037%5D+Solution%3A+Prove+Minkowski+indecomposability+of+every+FFS3+realization&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30037%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30037%2Faghilliotti-ffs3-indecomposable.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+3+exact+integer+arithmetic%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+Yost%E2%80%99s+%C2%A73+question+in+the+VADU+report.+Every+convex+realization+of+FFS3+is+Minkowski+indecomposable.+The+proof+shows+that+five+polar-face+relations+are+independent+by+a+sign+contradiction+around+a+five-cycle.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60+and+%60lean+Certificate.lean%60.+These+check+the+finite+certificate.+The+general+geometric+argument+is+in+proof.md.+Open+PR+%23842+addresses+Eberhard%E2%80%99s+distinct+%C2%A74+question+under+the+same+ID.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0AThe+branch+includes+the+showcase+feed+regenerated+for+this+submission.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30037-ffs3-indecomposable?expand=1&title=%5BARXM-30037%5D+Solution%3A+Prove+Minkowski+indecomposability+of+every+FFS3+realization) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/20054c072d0b1fc58d45972dc6b64d5dc3957674/submissions/solutions/ARXM-30037/aghilliotti-ffs3-indecomposable.json)

## Title

~~~text
[ARXM-30037] Solution: Prove Minkowski indecomposability of every FFS3 realization
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXM-30037
- **Submission file:** `submissions/solutions/ARXM-30037/aghilliotti-ffs3-indecomposable.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python 3 exact integer arithmetic, Lean 4.36

### Summary
Answers Yost’s §3 question in the VADU report. Every convex realization of FFS3 is Minkowski indecomposable. The proof shows that five polar-face relations are independent by a sign contradiction around a five-cycle.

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
From the artifact directory run `python3 verify.py` and `lean Certificate.lean`. These check the finite certificate. The general geometric argument is in proof.md. Open PR #842 addresses Eberhard’s distinct §4 question under the same ID. Repository checks passed. This problem has no registered verifier.

The branch includes the showcase feed regenerated for this submission.

Credited contributor @aghilliotti.
~~~
