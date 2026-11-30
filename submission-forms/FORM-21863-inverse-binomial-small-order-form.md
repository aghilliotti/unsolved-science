# [FORM-21863] Solution: An explicit constant for small-order inverse-binomial moments

Fork head `4f6f15b6a5091b41b029464300637178f4e618ad` passed the merge replay against upstream `f8f074b947cf897e271e62dcdab1ac7a5de61384` at 2026-11-30 14:56 UTC.

[PR #721](https://github.com/Okidoki9903/unsolved-science/pull/721) audits the critical-window limit and uniform rate. This result supplies the explicit small-order constant in Davis v4 Open Problems item 3.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21863-inverse-binomial-small-order?expand=1&title=%5BFORM-21863%5D+Solution%3A+An+explicit+constant+for+small-order+inverse-binomial+moments&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21863%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21863%2Faghilliotti-inverse-binomial-small-order.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+the+explicit+small-order+constant+question+in+Davis+v4%2C+Open+Problems+item+3.+For+integers+1%E2%89%A4n%E2%89%A43+and+m%E2%89%A5n%C2%B2%2C+the+absolute+error+in+Theorem+7+is+at+most+30+n%E2%81%B4%2Fm%C2%B2.+Lean+checks+the+normalized+Gamma+moments.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21863%2Fartifacts%2Faghilliotti-inverse-binomial-small-order%2FDavisMoments.lean%60.+Davis+v4%2C+pp.+19+and+27.+%60InverseBinomial.davis_small_order%60+checks+the+explicit+C+for+the+printed+Gamma+moments.+The+source+defines+B+for+n%E2%89%A54.+%23721+audits+the+critical+window.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21863-inverse-binomial-small-order?expand=1&title=%5BFORM-21863%5D+Solution%3A+An+explicit+constant+for+small-order+inverse-binomial+moments) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/4f6f15b6a5091b41b029464300637178f4e618ad/submissions/solutions/FORM-21863/aghilliotti-inverse-binomial-small-order.json)

## Title

~~~text
[FORM-21863] Solution: An explicit constant for small-order inverse-binomial moments
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21863
- **Submission file:** submissions/solutions/FORM-21863/aghilliotti-inverse-binomial-small-order.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
Answers the explicit small-order constant question in Davis v4, Open Problems item 3. For integers 1≤n≤3 and m≥n², the absolute error in Theorem 7 is at most 30 n⁴/m². Lean checks the normalized Gamma moments.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21863/artifacts/aghilliotti-inverse-binomial-small-order/DavisMoments.lean`. Davis v4, pp. 19 and 27. `InverseBinomial.davis_small_order` checks the explicit C for the printed Gamma moments. The source defines B for n≥4. #721 audits the critical window.

Credited contributor @aghilliotti.
~~~
