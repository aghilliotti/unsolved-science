# [FORM-22035] Solution: Refute the arbitrary-regular QAOA large-loop conjecture

Fork head `6a5fb602812c9dbb0abeb1e55ec299817d796725` passed the merge replay against upstream `7b7aaebe2cb7e306edb2beb0e10430d8ffc9cabb` at 2026-11-30 13:27 UTC.

We reran Binkowski’s Arb certificate for Theorem 8 from the pinned source. It covered 3,237,923 boxes, accepted 13,024 near-peak boxes and reproduced a uniform loss of at least 0.0029209162022571854, exceeding 1/400. [Certificate source](https://github.com/MarkAureli/wl-counterexample/tree/5f74aa9bbf605c6f1b569d9896f6c92a2420fd41)

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-22035-qaoa-large-loop-mixture?expand=1&title=%5BFORM-22035%5D+Solution%3A+Refute+the+arbitrary-regular+QAOA+large-loop+conjecture&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-22035%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-22035%2Faghilliotti-qaoa-large-loop-mixture.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%2C+Python+3%0A%0A%23%23%23+Summary%0ARefutes+the+arbitrary-regular+large-loop+conjecture+at+depth+two.+A+finite+disconnected+bipartite+9-regular+graph+has+optimized+QAOA+approximation+ratio+strictly+below+the+tree+optimum.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py%60+in+the+artifact+folder.+Binkowski+Thm.+8+supplies+uniform+loss.+Our+exact+check+proves+the+separate+tree+lower+bound.+Lean+checks+the+mixture.+Connected+and+cubic+versions+remain+open.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-22035-qaoa-large-loop-mixture?expand=1&title=%5BFORM-22035%5D+Solution%3A+Refute+the+arbitrary-regular+QAOA+large-loop+conjecture) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/6a5fb602812c9dbb0abeb1e55ec299817d796725/submissions/solutions/FORM-22035/aghilliotti-qaoa-large-loop-mixture.json)

## Title

~~~text
[FORM-22035] Solution: Refute the arbitrary-regular QAOA large-loop conjecture
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-22035
- **Submission file:** submissions/solutions/FORM-22035/aghilliotti-qaoa-large-loop-mixture.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36.0, Python 3

### Summary
Refutes the arbitrary-regular large-loop conjecture at depth two. A finite disconnected bipartite 9-regular graph has optimized QAOA approximation ratio strictly below the tree optimum.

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
- No registered verifier. Manual statement review.

## Notes for the maintainer
Run `python3 verify.py` in the artifact folder. Binkowski Thm. 8 supplies uniform loss. Our exact check proves the separate tree lower bound. Lean checks the mixture. Connected and cubic versions remain open.

Credited contributor @aghilliotti.
~~~
