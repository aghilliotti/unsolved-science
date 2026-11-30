# [FORM-21125] Solution: Exact Gabriel circle range counting with linear storage

**Fork verification is pending.** [Submission checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46384807778) · [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46384813910).

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21125-gabriel-union-counting?expand=1&title=%5BFORM-21125%5D+Solution%3A+Exact+Gabriel+circle+range+counting+with+linear+storage&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21125%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21125%2Faghilliotti-gabriel-union-counting.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%2C+Python+3%0A%0A%23%23%23+Summary%0ASolves+the+stated+sub-n%5E%281%2F2%2Bepsilon%29+Gabriel+circle+range-counting+target.+The+exact+union+count+takes+O%28sqrt+n%29+query+time+with+high+probability%2C+linear+storage+and+O%28n+log+n%29+expected+preprocessing.+A+deterministic+option+also+meets+the+target.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21125%2Fartifacts%2Faghilliotti-gabriel-union-counting%2FGabrielCounting.lean%60.+Gabriel+Circle+Range+Counting%2C+printed+p.+153.+PROOF.md+proves+the+exact+reduction+and+time+bounds.+Lean+checks+the+central+counting+identities.+Run+check_formula.py+in+the+artifact+folder+for+the+exact+replay.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21125-gabriel-union-counting?expand=1&title=%5BFORM-21125%5D+Solution%3A+Exact+Gabriel+circle+range+counting+with+linear+storage) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/aa06592f07886fa780c974810020383af00a6cfb/submissions/solutions/FORM-21125/aghilliotti-gabriel-union-counting.json)

## Title

~~~text
[FORM-21125] Solution: Exact Gabriel circle range counting with linear storage
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21125
- **Submission file:** submissions/solutions/FORM-21125/aghilliotti-gabriel-union-counting.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36.0, Python 3

### Summary
Solves the stated sub-n^(1/2+epsilon) Gabriel circle range-counting target. The exact union count takes O(sqrt n) query time with high probability, linear storage and O(n log n) expected preprocessing. A deterministic option also meets the target.

## Checklist (all PRs)
- [x] Submission layout follows repository rules.
- [x] Local CLI and PR-diff checks passed.
- [x] Public handle only.
- [x] Artifacts stay in the problem folder.
- [x] Problem brief and known dead ends reviewed.
- [x] Verifiers, tools, scripts, schemas and workflows unchanged.

### Solution / milestone
- [x] Solves the named source question.
- [x] Anti-loophole rule followed.

## Notes for the maintainer
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21125/artifacts/aghilliotti-gabriel-union-counting/GabrielCounting.lean`. Gabriel Circle Range Counting, printed p. 153. PROOF.md proves the exact reduction and time bounds. Lean checks the central counting identities. Run check_formula.py in the artifact folder for the exact replay. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
