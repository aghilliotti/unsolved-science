# [FORM-21908] Solution: The Cauchy limit for Nörlund polynomial zeros

Fork head `472ce5ea72d621109a6681000f7b7852fade444e` passed the merge replay against upstream `39e26741b29f4528d520aa0c98735b5bf14c6b48` at 2026-11-30 11:52 UTC.

[PR #792](https://github.com/Okidoki9903/unsolved-science/pull/792) audits the separate §12.1 zero-locus conjecture. This result answers the §12.2 limiting Cauchy law.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21908-norlund-cauchy-zero-law?expand=1&title=%5BFORM-21908%5D+Solution%3A+The+Cauchy+limit+for+N%C3%B6rlund+polynomial+zeros&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21908%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21908%2Faghilliotti-norlund-cauchy-zero-law.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AProves+Oury%E2%80%99s+%C2%A712.2+Cauchy+zero+law+for+every+fixed+positive+integer+order+of+the+N%C3%B6rlund+polynomials.+The+CDF+converges+at+every+real+cutoff%2C+with+uniform+error+O%28p%5E%28-1%2F2%29%29+proved+in+writing.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21908%2Fartifacts%2Faghilliotti-norlund-cauchy-zero-law%2FRootGrid.lean%60.+Oury+%C2%A712.2+p43.+Lean+checks+exact+Cauchy+CDF+limit+for+the+source+finite-difference+roots%2C+conditional+on+published+KTV+Prop.+2.5+degree%2C+line+and+simplicity+facts+mapped+in+manuscript.+L%C3%B3pez%E2%80%93Temme+credited.+%23792+treats+%C2%A712.1+instead.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21908-norlund-cauchy-zero-law?expand=1&title=%5BFORM-21908%5D+Solution%3A+The+Cauchy+limit+for+N%C3%B6rlund+polynomial+zeros) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/472ce5ea72d621109a6681000f7b7852fade444e/submissions/solutions/FORM-21908/aghilliotti-norlund-cauchy-zero-law.json)

## Title

~~~text
[FORM-21908] Solution: The Cauchy limit for Nörlund polynomial zeros
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21908
- **Submission file:** submissions/solutions/FORM-21908/aghilliotti-norlund-cauchy-zero-law.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
Proves Oury’s §12.2 Cauchy zero law for every fixed positive integer order of the Nörlund polynomials. The CDF converges at every real cutoff, with uniform error O(p^(-1/2)) proved in writing.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21908/artifacts/aghilliotti-norlund-cauchy-zero-law/RootGrid.lean`. Oury §12.2 p43. Lean checks exact Cauchy CDF limit for the source finite-difference roots, conditional on published KTV Prop. 2.5 degree, line and simplicity facts mapped in manuscript. López–Temme credited. #792 treats §12.1 instead. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
