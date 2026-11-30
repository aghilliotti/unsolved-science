# [FORM-20436] Solution: Classify local multiset dimension of bicyclic theta graphs

**Fork verification is pending.** [Submission checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46361649470) · [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46361653129).

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20436-local-multiset-dimension-bicyclic?expand=1&title=%5BFORM-20436%5D+Solution%3A+Classify+local+multiset+dimension+of+bicyclic+theta+graphs&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20436%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20436%2Faghilliotti-local-multiset-dimension-bicyclic.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+arithmetic%2C+Lean+4.36.0%0A%0A%23%23%23+Summary%0ASolves+the+theta+case+of+Problem+17+of+Farhan%2C+Klav%C5%BEar%2C+Kuziak+and+Yero%27s+survey.+For+a+nonbipartite+theta+core+with+arbitrary+attached+trees%2C+an+exact+test+determines+whether+its+attachment+heights+permit+dimension+2.+Explicit+core+landmarks+give+dimension+3+otherwise.+The+test+takes+O%28n+%2B+c%C2%B2%29+time%2C+where+c+is+the+core+order.+The+manuscript+includes+the+figure-eight+and+bipartite+cases+for+completeness.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+verify.py+and+python3+audit_pair_test.py+in+the+artifact+directory.+The+written+proof+covers+nonbipartite+theta+cores+with+attached+trees.+Lean+checks+the+local+distance-collision+and+depth+identities.+Figure-eight+and+bipartite+results+are+included+for+context+and+credited+in+PROOF.md.%0A%0A%0ARepository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20436-local-multiset-dimension-bicyclic?expand=1&title=%5BFORM-20436%5D+Solution%3A+Classify+local+multiset+dimension+of+bicyclic+theta+graphs) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/72ec20b429ce09bc950a21767434cea7ac840573/submissions/solutions/FORM-20436/aghilliotti-local-multiset-dimension-bicyclic.json)

## Title

~~~text
[FORM-20436] Solution: Classify local multiset dimension of bicyclic theta graphs
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20436
- **Submission file:** `submissions/solutions/FORM-20436/aghilliotti-local-multiset-dimension-bicyclic.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact arithmetic, Lean 4.36.0

### Summary
Solves the theta case of Problem 17 of Farhan, Klavžar, Kuziak and Yero's survey. For a nonbipartite theta core with arbitrary attached trees, an exact test determines whether its attachment heights permit dimension 2. Explicit core landmarks give dimension 3 otherwise. The test takes O(n + c²) time, where c is the core order. The manuscript includes the figure-eight and bipartite cases for completeness.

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
Run python3 verify.py and python3 audit_pair_test.py in the artifact directory. The written proof covers nonbipartite theta cores with attached trees. Lean checks the local distance-collision and depth identities. Figure-eight and bipartite results are included for context and credited in PROOF.md.


Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
