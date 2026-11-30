# [ARXC-30006] Solution: Prove a uniform cutoff for Costas dot addition

Fork head `0ae104578282b2892a1819aba989b2abc7aa30b9` passed the merge replay against upstream `39e26741b29f4528d520aa0c98735b5bf14c6b48` at 2026-11-30 12:10 UTC.

[PR #659](https://github.com/Okidoki9903/unsolved-science/pull/659) is a collection and classification spec audit. This result answers Drakakis’s finite-cutoff question in Problem 11.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30006-costas-dot-addition-cutoff?expand=1&title=%5BARXC-30006%5D+Solution%3A+Prove+a+uniform+cutoff+for+Costas+dot+addition&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30006%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30006%2Faghilliotti-costas-dot-addition-cutoff.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+3%2C+Lean+4%0A%0A%23%23%23+Summary%0AAll+five+Costas+dot-addition+constructions+in+Drakakis%27s+Section+3.2.2+fail+over+fields+of+size+at+least+2%5E100.+This+answers+the+finite-cutoff+question+in+Problem+11%2C+uniformly+over+primitive+elements%2C+phases%2C+and+insertion+offsets.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Section+5.2+Problem+11+of+arXiv%3A1102.5727v1.+Read+SOLUTION.md+for+the+all-field+proof+using+Fu%E2%80%93Wan+Thms+4.5%E2%80%934.6.+Python+replays+6%2C728+finite+candidates.+Lean+checks+field+identities+and+intervals.+Merged+%23659+is+a+separate+spec+audit.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30006-costas-dot-addition-cutoff?expand=1&title=%5BARXC-30006%5D+Solution%3A+Prove+a+uniform+cutoff+for+Costas+dot+addition) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/0ae104578282b2892a1819aba989b2abc7aa30b9/submissions/solutions/ARXC-30006/aghilliotti-costas-dot-addition-cutoff.json)

## Title

~~~text
[ARXC-30006] Solution: Prove a uniform cutoff for Costas dot addition
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXC-30006
- **Submission file:** submissions/solutions/ARXC-30006/aghilliotti-costas-dot-addition-cutoff.json
- **Models / engines used:** GPT-6.2 Sol (medium), Python 3, Lean 4

### Summary
All five Costas dot-addition constructions in Drakakis's Section 3.2.2 fail over fields of size at least 2^100. This answers the finite-cutoff question in Problem 11, uniformly over primitive elements, phases, and insertion offsets.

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
From the artifact directory run `python3 verify.py`. Section 5.2 Problem 11 of arXiv:1102.5727v1. Read SOLUTION.md for the all-field proof using Fu–Wan Thms 4.5–4.6. Python replays 6,728 finite candidates. Lean checks field identities and intervals. Merged #659 is a separate spec audit.

Credited contributor @aghilliotti.
~~~
