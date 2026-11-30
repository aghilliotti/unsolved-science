# [ARXM-30062] Disprove equivalence of 1-almost-greedy and 1-semi-greedy bases in Question 4

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30062-almost-not-semigreedy?expand=1&title=%5BARXM-30062%5D+Disprove+equivalence+of+1-almost-greedy+and+1-semi-greedy+bases+in+Question+4&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30062%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30062%2Faghilliotti-almost-not-semigreedy.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+3+exact+rational+arithmetic%0A%0A%23%23%23+Summary%0AAnswers+Garc%C3%ADa%E2%80%99s+Question+4+in+the+negative.+An+explicit+norm+on+real+%E2%84%93%C2%B9+gives+a+normalized+Schauder+basis+with+Property+%28A%29%2C+hence+1-almost-greedy.+Its+one-term+Chebyshev+greedy+error+is+at+least+16%2F15%2C+while+an+alternative+has+error+101%2F100.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py%60+in+the+artifact+directory+for+the+exact+rational+witness.+PROOF.md+proves+the+norm%2C+basis+and+Property+%28A%29+assertions+for+all+vectors.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30062-almost-not-semigreedy?expand=1&title=%5BARXM-30062%5D+Disprove+equivalence+of+1-almost-greedy+and+1-semi-greedy+bases+in+Question+4) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/fa0a485558169b1075a2d12b591af63e8bd671fb/submissions/solutions/ARXM-30062/aghilliotti-almost-not-semigreedy.json)

## Title

~~~text
[ARXM-30062] Disprove equivalence of 1-almost-greedy and 1-semi-greedy bases in Question 4
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXM-30062
- **Submission file:** `submissions/solutions/ARXM-30062/aghilliotti-almost-not-semigreedy.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python 3 exact rational arithmetic

### Summary
Answers García’s Question 4 in the negative. An explicit norm on real ℓ¹ gives a normalized Schauder basis with Property (A), hence 1-almost-greedy. Its one-term Chebyshev greedy error is at least 16/15, while an alternative has error 101/100.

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
Run `python3 verify.py` in the artifact directory for the exact rational witness. PROOF.md proves the norm, basis and Property (A) assertions for all vectors. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
