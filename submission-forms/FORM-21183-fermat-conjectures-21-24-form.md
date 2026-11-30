# [FORM-21183] Solution: Classify Coman’s Fermat Conjectures 21–24 under both conventions

**Fork verification is pending.** [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46360528966).

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21183-classify-fermat-conjectures?expand=1&title=%5BFORM-21183%5D+Solution%3A+Classify+Coman%E2%80%99s+Fermat+Conjectures+21%E2%80%9324+under+both+conventions&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21183%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-21183%2Faghilliotti-fermat-conjectures-21-24.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36.0%2C+Mathlib+v4.36.0%0A%0A%23%23%23+Summary%0AUnder+the+source%E2%80%99s+a%E2%81%BF%E2%89%A1a+convention%2C+Conjectures+21%E2%80%9323+hold+and+both+bases+in+Conjecture+24+work+exactly+when+k%E2%89%A21+mod+p.+The+proof+also+classifies+the+four+claims+under+the+exponent-minus-one+convention%2C+including+its+exceptions.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ACheck+ShiftedFermat.lean+with+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21183%2Fartifacts%2Faghilliotti-fermat-conjectures-21-24%2FShiftedFermat.lean%60+from+the+repository+root.+Earlier+PR+%23668+concerns+Conjecture+19.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0AThe+branch+includes+the+showcase+feed+regenerated+for+this+submission.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21183-classify-fermat-conjectures?expand=1&title=%5BFORM-21183%5D+Solution%3A+Classify+Coman%E2%80%99s+Fermat+Conjectures+21%E2%80%9324+under+both+conventions) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/df1954141579f9df89bd7e83e72392507baf13bd/submissions/solutions/FORM-21183/aghilliotti-fermat-conjectures-21-24.json)

## Title

~~~text
[FORM-21183] Solution: Classify Coman’s Fermat Conjectures 21–24 under both conventions
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21183
- **Submission file:** `submissions/solutions/FORM-21183/aghilliotti-fermat-conjectures-21-24.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36.0, Mathlib v4.36.0

### Summary
Under the source’s aⁿ≡a convention, Conjectures 21–23 hold and both bases in Conjecture 24 work exactly when k≢1 mod p. The proof also classifies the four claims under the exponent-minus-one convention, including its exceptions.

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
Check ShiftedFermat.lean with `python tools/lean_check.py --require-compile submissions/solutions/FORM-21183/artifacts/aghilliotti-fermat-conjectures-21-24/ShiftedFermat.lean` from the repository root. Earlier PR #668 concerns Conjecture 19. Repository checks passed. This problem has no registered verifier.

The branch includes the showcase feed regenerated for this submission.

Credited contributor @aghilliotti.
~~~
