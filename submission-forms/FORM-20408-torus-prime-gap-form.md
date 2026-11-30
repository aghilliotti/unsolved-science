# [FORM-20408] Solution: Exclude a proposed vertex of the four-dimensional torus coloring region

**Fork verification is pending.** [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46360519814).

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20408-torus-prime-gap?expand=1&title=%5BFORM-20408%5D+Solution%3A+Exclude+a+proposed+vertex+of+the+four-dimensional+torus+coloring+region&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20408%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20408%2Faghilliotti-torus-prime-gap.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+modular+arithmetic%2C+Lean+4.36%0A%0A%23%23%23+Summary%0ARefutes+the+proposed+convex+hull+in+%C2%A76+of+the+Leader+collection.+The+bound+80p_R+%E2%88%92+64p_B+%E2%89%A4+25+%E2%88%92+1%2F32%5E4+excludes+%285%2F8%2C+25%2F64%29%2C+including+from+the+asymptotic+region.+The+full+region+remains+open.+The+argument+also+excludes+independent+exact+r-covers+when+2m%2Br+is+prime+and+r%E2%89%A52%2C+including+%28m%2Cr%29%3D%284%2C3%29.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify_spectrum.py%60+in+the+artifact+directory.+Python+and+Lean+check+the+finite+14%2C641-mode+obstruction.+SOLUTION.md+proves+the+recurrence+and+quantitative+gap.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0AThe+branch+includes+the+showcase+feed+regenerated+for+this+submission.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20408-torus-prime-gap?expand=1&title=%5BFORM-20408%5D+Solution%3A+Exclude+a+proposed+vertex+of+the+four-dimensional+torus+coloring+region) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/e10371755639638d09f1c1d637d5b498444ec5c2/submissions/solutions/FORM-20408/aghilliotti-torus-prime-gap.json)

## Title

~~~text
[FORM-20408] Solution: Exclude a proposed vertex of the four-dimensional torus coloring region
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20408
- **Submission file:** `submissions/solutions/FORM-20408/aghilliotti-torus-prime-gap.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact modular arithmetic, Lean 4.36

### Summary
Refutes the proposed convex hull in §6 of the Leader collection. The bound 80p_R − 64p_B ≤ 25 − 1/32^4 excludes (5/8, 25/64), including from the asymptotic region. The full region remains open. The argument also excludes independent exact r-covers when 2m+r is prime and r≥2, including (m,r)=(4,3).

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
Run `python3 verify_spectrum.py` in the artifact directory. Python and Lean check the finite 14,641-mode obstruction. SOLUTION.md proves the recurrence and quantitative gap. Repository checks passed. This problem has no registered verifier.

The branch includes the showcase feed regenerated for this submission.

Credited contributor @aghilliotti.
~~~
