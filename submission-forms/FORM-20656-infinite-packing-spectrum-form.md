# [FORM-20656] Solution: Prove that all infinite cardinals occur as group packing numbers

**Fork verification is pending.** [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46360528780).

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20656-infinite-packing-spectrum?expand=1&title=%5BFORM-20656%5D+Solution%3A+Prove+that+all+infinite+cardinals+occur+as+group+packing+numbers&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20656%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20656%2Faghilliotti-infinite-packing-spectrum.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36.0+and+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Protasov%E2%80%99s+Problem+1+affirmatively.+For+every+infinite+group+G+and+infinite+cardinal+%CE%BA%E2%89%A4%7CG%7C%2C+some+nonempty+A%E2%8A%86G+has+a+disjoint+family+of+%CE%BA+left+translates+and+no+larger+disjoint+family.+The+proof+extends+Lyaskovska%E2%80%99s+abelian+forbidden-difference+construction+to+arbitrary+groups+and+proves+the+exact+packing+number+using+an+injection.+Lean+formalizes+the+transfinite+construction+and+both+cardinal+bounds%2C+including+for+singular+cardinals.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+theorem+uses+left+translates+and+includes+singular+cardinals.+From+the+repository+root+run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20656%2Fartifacts%2Faghilliotti-infinite-packing-spectrum%2FPackingSpectrum.lean%60.+Lean+checks+the+transfinite+construction+and+both+cardinal+bounds.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0AThe+branch+includes+the+showcase+feed+regenerated+for+this+submission.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20656-infinite-packing-spectrum?expand=1&title=%5BFORM-20656%5D+Solution%3A+Prove+that+all+infinite+cardinals+occur+as+group+packing+numbers) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/2af9a83fff96c887fd6f4a08069fccf311d3102d/submissions/solutions/FORM-20656/aghilliotti-infinite-packing-spectrum.json)

## Title

~~~text
[FORM-20656] Solution: Prove that all infinite cardinals occur as group packing numbers
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20656
- **Submission file:** `submissions/solutions/FORM-20656/aghilliotti-infinite-packing-spectrum.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36.0 and Mathlib

### Summary
Answers Protasov’s Problem 1 affirmatively. For every infinite group G and infinite cardinal κ≤|G|, some nonempty A⊆G has a disjoint family of κ left translates and no larger disjoint family. The proof extends Lyaskovska’s abelian forbidden-difference construction to arbitrary groups and proves the exact packing number using an injection. Lean formalizes the transfinite construction and both cardinal bounds, including for singular cardinals.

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
The theorem uses left translates and includes singular cardinals. From the repository root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20656/artifacts/aghilliotti-infinite-packing-spectrum/PackingSpectrum.lean`. Lean checks the transfinite construction and both cardinal bounds. Repository checks passed. This problem has no registered verifier.

The branch includes the showcase feed regenerated for this submission.

Credited contributor @aghilliotti.
~~~
