# [ARXC-30163] Solution: Prove Conjecture 6.3 with three voter classes

Fork head `cb24980fa39d6b51ea2ac6ddf30905cccc933a0f` passed the merge replay against upstream `39e26741b29f4528d520aa0c98735b5bf14c6b48` at 2026-11-30 11:54 UTC.

[PR #520](https://github.com/Okidoki9903/unsolved-science/pull/520) is a bounded-weight enumeration dead end. This result proves Conjecture 6.3 with three voter classes.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30163-invariant-trades-three-classes?expand=1&title=%5BARXC-30163%5D+Solution%3A+Prove+Conjecture+6.3+with+three+voter+classes&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30163%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30163%2Faghilliotti-invariant-trades-three-classes.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AProves+Conjecture+6.3+with+exactly+three+voter+classes.+For+every+r+%E2%89%A5+5+and+m+%E2%89%A5+3+the+constructed+game+has+r+shift-minimal+winning+types+and+shortest+invariant+trade+of+length+m%2B1.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FARXC-30163%2Fartifacts%2Faghilliotti-invariant-trades-three-classes%2FTradeThree.lean%60.+Lemma+6.1+is+the+two-row+case.+This+proves+invariant+trades+only.+%23520+covers+bounded-weight+enumeration.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30163-invariant-trades-three-classes?expand=1&title=%5BARXC-30163%5D+Solution%3A+Prove+Conjecture+6.3+with+three+voter+classes) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/cb24980fa39d6b51ea2ac6ddf30905cccc933a0f/submissions/solutions/ARXC-30163/aghilliotti-invariant-trades-three-classes.json)

## Title

~~~text
[ARXC-30163] Solution: Prove Conjecture 6.3 with three voter classes
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXC-30163
- **Submission file:** submissions/solutions/ARXC-30163/aghilliotti-invariant-trades-three-classes.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36.0

### Summary
Proves Conjecture 6.3 with exactly three voter classes. For every r ≥ 5 and m ≥ 3 the constructed game has r shift-minimal winning types and shortest invariant trade of length m+1.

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
Run `python3 tools/lean_check.py --require-compile submissions/solutions/ARXC-30163/artifacts/aghilliotti-invariant-trades-three-classes/TradeThree.lean`. Lemma 6.1 is the two-row case. This proves invariant trades only. #520 covers bounded-weight enumeration. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
