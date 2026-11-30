# [FORM-20154] Count marked standard Young tableaux in Han’s Problem 6.2

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20154-marked-tableaux-pfaffian?expand=1&title=%5BFORM-20154%5D+Count+marked+standard+Young+tableaux+in+Han%E2%80%99s+Problem+6.2)

GitHub fills the title. Copy the description below into the form. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/68ec76649fc48fcc5a4bcd1b0443f08b13f52867/submissions/solutions/FORM-20154/aghilliotti-marked-tableaux-pfaffian.json)

## Title

~~~text
[FORM-20154] Count marked standard Young tableaux in Han’s Problem 6.2
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20154
- **Submission file:** `submissions/solutions/FORM-20154/aghilliotti-marked-tableaux-pfaffian.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact integer and rational arithmetic

### Summary
Answers the enumeration question in Problem 6.2. A Pfaffian coefficient formula of order at most n+1 counts marked standard Young tableaux in polynomial time and covers the distinguished-cell hook distribution. The separate product-series question remains open.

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
Run `python3 verify.py --max-n 12` in the artifact directory to compare exact counts with independent corner recursion. SOLUTION.md proves the identity for every n. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
