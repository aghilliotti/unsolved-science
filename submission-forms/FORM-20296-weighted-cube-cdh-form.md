# [FORM-20296] Solution: Weighted Hilbert cubes fail Lipschitz CDH

**Current-base revalidation underway.** Upstream [PR #2416](https://github.com/Okidoki9903/unsolved-science/pull/2416) changed the submission rules and verification workflow at `82dd7acb`. Checks against `c863d427` are historical. The exact packets remain available while the team reruns the current checks.

**Ready for Dot.** Dot performs final review and opens the upstream PR.

The upstream PR-event checks passed locally for fork head `69893598e8e0bbe233f1cd768fbb4ef531ef16b1` against `c863d427694e40e6b5414d61c59eab8ab6beb55d`, including the changed Lean proofs and Lean self-tests. Dot handles final review and opening. The additional hosted full-repository Lean scan is still running. [Fork Lean run](https://github.com/aghilliotti/unsolved-science/actions/runs/46481706708)

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20296-weighted-cube-cdh?expand=1&title=%5BFORM-20296%5D+Solution%3A+Weighted+Hilbert+cubes+fail+Lipschitz+CDH&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20296%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20296%2Faghilliotti-weighted-cube-cdh.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AThe+weighted+maximum+metric+on+the+Hilbert+cube+fails+Lipschitz+countable+dense+homogeneity+for+every+positive+decreasing+weight+sequence+tending+to+zero.+Two+explicit+dense+countable+sets+refute+Problem+29+at+tolerance+1%2F4+because+moving+the+origin+to+an+interior+coordinate+requires+distortion+ratio+at+least+2.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ADijkstra%27s+weighted+maximum+metric+is+exact.+Lean+proves+the+countable+dense+witnesses+and+the+full+counterexample.+From+root+run+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20296%2Fartifacts%2F%2A%2F%2A.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20296-weighted-cube-cdh?expand=1&title=%5BFORM-20296%5D+Solution%3A+Weighted+Hilbert+cubes+fail+Lipschitz+CDH) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/69893598e8e0bbe233f1cd768fbb4ef531ef16b1/submissions/solutions/FORM-20296/aghilliotti-weighted-cube-cdh.json)

## Title

~~~text
[FORM-20296] Solution: Weighted Hilbert cubes fail Lipschitz CDH
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20296
- **Submission file:** submissions/solutions/FORM-20296/aghilliotti-weighted-cube-cdh.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib

### Summary
The weighted maximum metric on the Hilbert cube fails Lipschitz countable dense homogeneity for every positive decreasing weight sequence tending to zero. Two explicit dense countable sets refute Problem 29 at tolerance 1/4 because moving the origin to an interior coordinate requires distortion ratio at least 2.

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
Dijkstra's weighted maximum metric is exact. Lean proves the countable dense witnesses and the full counterexample. From root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20296/artifacts/*/*.lean`.

Credited contributor @aghilliotti.
~~~
