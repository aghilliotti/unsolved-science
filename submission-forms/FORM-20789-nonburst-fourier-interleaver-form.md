# [FORM-20789] Solution: Ill-conditioned non-bursty DFT erasures

Fork head `516f092dbb9b07fbb4cb68c8feb3a304c18e330c` passed the merge replay against upstream `cd019df6c8b67678aa433187fbada51d1c9d60a2` at 2026-11-30 15:38 UTC.

[PR #621](https://github.com/Okidoki9903/unsolved-science/pull/621) is a merged specification audit proposing contiguous-burst benchmarks. This result answers §4’s separate non-bursty existence question with a single mask for every coefficient permutation.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20789-nonburst-fourier-interleaver?expand=1&title=%5BFORM-20789%5D+Solution%3A+Ill-conditioned+non-bursty+DFT+erasures&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20789%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20789%2Faghilliotti-nonburst-fourier-interleaver.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+the+existence+question+for+poorly+conditioned+non-bursty+erasure+patterns+in+Ferreira%2C+Santos+and+Afreixo%2C+EUSIPCO+2004+%C2%A74.+For+every+odd+K%E2%89%A53+and+N%3D2K%2C+a+single+common+mask+retains+K+samples+with+maximum+cyclic+erased+run+three.+The+first+channel+remains+injective%2C+but+the+two-channel+Fourier+frame+bound+ratio+is+at+least+K%C2%B2+for+every+coefficient+permutation.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20789%2Fartifacts%2Faghilliotti-nonburst-fourier-interleaver%2FErasure.lean%60.+Lean+certifies+the+%C2%A74+mask%2C+injectivity%2C+and+K%C2%B2+frame+ratio.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20789-nonburst-fourier-interleaver?expand=1&title=%5BFORM-20789%5D+Solution%3A+Ill-conditioned+non-bursty+DFT+erasures) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/516f092dbb9b07fbb4cb68c8feb3a304c18e330c/submissions/solutions/FORM-20789/aghilliotti-nonburst-fourier-interleaver.json)

## Title

~~~text
[FORM-20789] Solution: Ill-conditioned non-bursty DFT erasures
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20789
- **Submission file:** submissions/solutions/FORM-20789/aghilliotti-nonburst-fourier-interleaver.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
Answers the existence question for poorly conditioned non-bursty erasure patterns in Ferreira, Santos and Afreixo, EUSIPCO 2004 §4. For every odd K≥3 and N=2K, a single common mask retains K samples with maximum cyclic erased run three. The first channel remains injective, but the two-channel Fourier frame bound ratio is at least K² for every coefficient permutation.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20789/artifacts/aghilliotti-nonburst-fourier-interleaver/Erasure.lean`. Lean certifies the §4 mask, injectivity, and K² frame ratio.

Credited contributor @aghilliotti.
~~~
