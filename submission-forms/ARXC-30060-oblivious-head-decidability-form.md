# [ARXC-30060] Solution: Settle emptiness and equivalence with data-independent heads

**Fork verification is pending.** [Submission checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46373276913) · [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46373281542).

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30060-oblivious-head-decidability?expand=1&title=%5BARXC-30060%5D+Solution%3A+Settle+emptiness+and+equivalence+with+data-independent+heads&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30060%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30060%2Faghilliotti-oblivious-head-decidability.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+%C2%A74.2+item+%282%29+on+decidability.+Equivalence+and+nonemptiness+are+undecidable+already+for+deterministic+one-way+finite+automata+with+two+data-independent+heads+on+a+fixed+schedule.+A+queue+certificate+is+verified+by+one+head+reading+pops+and+a+second+head+checking+the+two+outputs+per+step.+Both+problems+are+decidable+with+one+head.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Resolves+%C2%A74.2%282%29+with+a+fixed+two-head+reduction+and+one-head+boundary.+Independently+reviewed.+Lean+FIFO+invariant+and+135%2C720+exact+scan+checks.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30060-oblivious-head-decidability?expand=1&title=%5BARXC-30060%5D+Solution%3A+Settle+emptiness+and+equivalence+with+data-independent+heads) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/973a75d5263e39b2a65254ad3f609429d9d0f422/submissions/solutions/ARXC-30060/aghilliotti-oblivious-head-decidability.json)

## Title

~~~text
[ARXC-30060] Solution: Settle emptiness and equivalence with data-independent heads
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXC-30060
- **Submission file:** submissions/solutions/ARXC-30060/aghilliotti-oblivious-head-decidability.json
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact, Lean 4.36

### Summary
Answers §4.2 item (2) on decidability. Equivalence and nonemptiness are undecidable already for deterministic one-way finite automata with two data-independent heads on a fixed schedule. A queue certificate is verified by one head reading pops and a second head checking the two outputs per step. Both problems are decidable with one head.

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
From the artifact directory run `python3 verify.py`. Resolves §4.2(2) with a fixed two-head reduction and one-head boundary. Independently reviewed. Lean FIFO invariant and 135,720 exact scan checks.

Credited contributor @aghilliotti.
~~~
