# [ARXM-30020] Prove the sharp order-27 stability threshold in Holtz–Schneider Problem 3a(i)

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30020-holtz-stability-threshold?expand=1&title=%5BARXM-30020%5D+Prove+the+sharp+order-27+stability+threshold+in+Holtz%E2%80%93Schneider+Problem+3a%28i%29&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30020%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30020%2Faghilliotti-holtz-stability-threshold.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+integer+and+rational+arithmetic%0A%0A%23%23%23+Summary%0ASolves+Problem+3a%28i%29.+The+Holtz+Toeplitz%E2%80%93Hessenberg+family+is+positive+stable+through+order+27+for+all+0%3Ct%3C1.+The+order-28+matrix+A_%7B28%2C13%2C1%2F5%7D+is+unstable%2C+making+27+sharp.+Classes+%28ii%29%E2%80%93%28iv%29+remain+open+here.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py+%3E+reproduced.csv%60+in+the+artifact+directory+and+compare+with+stability.csv.+It+checks+5%2C850+symbolic+Hurwitz+minors+and+the+witness%E2%80%99s+negative+order-25+minor.+Open+PR+%23606+addresses+Problem+3c+under+the+same+ID.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30020-holtz-stability-threshold?expand=1&title=%5BARXM-30020%5D+Prove+the+sharp+order-27+stability+threshold+in+Holtz%E2%80%93Schneider+Problem+3a%28i%29) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/e27bdcd2dc6e1c834f1fdfa4b1f02147c49a7ea2/submissions/solutions/ARXM-30020/aghilliotti-holtz-stability-threshold.json)

## Title

~~~text
[ARXM-30020] Prove the sharp order-27 stability threshold in Holtz–Schneider Problem 3a(i)
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXM-30020
- **Submission file:** `submissions/solutions/ARXM-30020/aghilliotti-holtz-stability-threshold.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact integer and rational arithmetic

### Summary
Solves Problem 3a(i). The Holtz Toeplitz–Hessenberg family is positive stable through order 27 for all 0<t<1. The order-28 matrix A_{28,13,1/5} is unstable, making 27 sharp. Classes (ii)–(iv) remain open here.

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
Run `python3 verify.py > reproduced.csv` in the artifact directory and compare with stability.csv. It checks 5,850 symbolic Hurwitz minors and the witness’s negative order-25 minor. Open PR #606 addresses Problem 3c under the same ID. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
