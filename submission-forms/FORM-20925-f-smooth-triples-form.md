# [FORM-20925] Solution: The four F-smooth primitive triples are complete

**Current-base revalidation underway.** Last checked on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b`. Review is on hold for `96ad16e6184b136a5fa81715ee19c99c6625fb26`. The repository-wide Lean integration test and strict community rebuild fail on line 309 of the merged FORM-20305 proof. The same integration failure reproduced on clean upstream. [Upstream source](https://github.com/Okidoki9903/unsolved-science/blob/96ad16e6184b136a5fa81715ee19c99c6625fb26/submissions/solutions/FORM-20305/artifacts/unbowedgod-linz15-uninorms/Linz15.lean#L309).

**Saved form for Dot.** Wait for current-base verification before opening the upstream PR.

The full upstream PR-event workflow passed locally for fork head `67e8a7a2622673299884188a0e75fa8be74828ef` against upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:55 UTC.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20925-f-smooth-triples?expand=1&title=%5BFORM-20925%5D+Solution%3A+The+four+F-smooth+primitive+triples+are+complete&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20925%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20925%2Faghilliotti-f-smooth-triples.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36.0%0A%0A%23%23%23+Summary%0A%0AAnswers+%C2%A75+item+4.+The+four+printed+triples+exhaust+those+with+5-smooth+F%28a%2Cb%2C720%29.+Integrality+forces+m%28m%2Bn%29+to+divide+10%2C368%2C000%3B+then+smoothness+is+equivalent+to+both+legs+being+5-smooth.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AReplay+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20925%2Fartifacts%2Faghilliotti-f-smooth-triples%2FSmoothTriples.lean%60.+Lean+checks+the+actual+rational+formula.+The+original+table+was+bounded.+%23666+is+an+audit+of+item+1.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20925-f-smooth-triples?expand=1&title=%5BFORM-20925%5D+Solution%3A+The+four+F-smooth+primitive+triples+are+complete) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/67e8a7a2622673299884188a0e75fa8be74828ef/submissions/solutions/FORM-20925/aghilliotti-f-smooth-triples.json)

Official single-entry verification and comparison passed on upstream `eeea7bc22b9913dcdafa941639f91c50e2f9999b` at 2026-12-01 00:56 UTC.

## Title

~~~text
[FORM-20925] Solution: The four F-smooth primitive triples are complete
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20925
- **Submission file:** submissions/solutions/FORM-20925/aghilliotti-f-smooth-triples.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36.0

### Summary

Answers §5 item 4. The four printed triples exhaust those with 5-smooth F(a,b,720). Integrality forces m(m+n) to divide 10,368,000; then smoothness is equivalent to both legs being 5-smooth.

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
Replay `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20925/artifacts/aghilliotti-f-smooth-triples/SmoothTriples.lean`. Lean checks the actual rational formula. The original table was bounded. #666 is an audit of item 1.

Credited contributor @aghilliotti.
~~~
