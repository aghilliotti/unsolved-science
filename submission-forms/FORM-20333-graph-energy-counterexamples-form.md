# [FORM-20333] Disprove the graph-energy maximizer in Conjecture 5.13

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20333-graph-energy-counterexamples?expand=1&title=%5BFORM-20333%5D+Disprove+the+graph-energy+maximizer+in+Conjecture+5.13&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20333%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20333%2Faghilliotti-graph-energy-counterexamples.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+arithmetic%2C+Lean+4.36.0%0A%0A%23%23%23+Summary%0ARefutes+Aouchiche%2C+Caporossi+and+Hansen%E2%80%99s+Conjecture+5.13.+At+34+vertices+and+cycle+rank+five%2C+the+attachment+counts+%282%2C1%2C0%2C2%29+beat+the+proposed+%283%2C0%2C0%2C2%29+by+strictly+more+than+7871%2F500000+in+adjacency+energy.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+check.py%60+in+the+artifact+directory+for+exact+characteristic+polynomials+and+root+bounds.+Lean+checks+bracket+arithmetic.+PROOF.md+proves+the+finite+comparison+and+the+infinite+extensions.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20333-graph-energy-counterexamples?expand=1&title=%5BFORM-20333%5D+Disprove+the+graph-energy+maximizer+in+Conjecture+5.13) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/175273f08ec618efa959dc8b8f8494423e5fc034/submissions/solutions/FORM-20333/aghilliotti-graph-energy-counterexamples.json)

## Title

~~~text
[FORM-20333] Disprove the graph-energy maximizer in Conjecture 5.13
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20333
- **Submission file:** `submissions/solutions/FORM-20333/aghilliotti-graph-energy-counterexamples.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact arithmetic, Lean 4.36.0

### Summary
Refutes Aouchiche, Caporossi and Hansen’s Conjecture 5.13. At 34 vertices and cycle rank five, the attachment counts (2,1,0,2) beat the proposed (3,0,0,2) by strictly more than 7871/500000 in adjacency energy.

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
Run `python3 check.py` in the artifact directory for exact characteristic polynomials and root bounds. Lean checks bracket arithmetic. PROOF.md proves the finite comparison and the infinite extensions. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
