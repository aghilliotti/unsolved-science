# [FORM-21572] Spec audit: Specify the lagged noise moments needed for stability

Fork head `a0da03313c3e3df23aec8406e0ca71ef8f2f8e5f` passed the merge replay against upstream `39e26741b29f4528d520aa0c98735b5bf14c6b48` at 2026-11-30 11:54 UTC.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21572-spec-audit-lagged-noise-moments?expand=1&title=%5BFORM-21572%5D+Spec+audit%3A+Specify+the+lagged+noise+moments+needed+for+stability&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+spec_audit%0A-+%2A%2AProblem%3A%2A%2A+FORM-21572%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21572%2Faghilliotti-spec-audit-lagged-noise-moments.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AIdentifies+the+lagged+conditional+noise+moments+missing+from+Eq.+%281.2%29+and+needed+in+Appendix+A.3.+An+exact+counterexample+under+the+printed+marginal+moments+shows+why+the+specification+must+disambiguate+the+noise+law.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Spec+audit%0A-+%5Bx%5D+Spec+loophole+documented.%0A-+%5Bx%5D+Proposed+fix+supplied.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21572%2Fartifacts%2Faghilliotti-spec-audit-lagged-noise-moments%2FLiteralNoise.lean%60.+Eq.+%281.2%29+gives+marginal+moments.+Appendix+A.3+uses+conditional+moments+at+the+lag.+AUDIT.md+proposes+exact+replacement+hypotheses+and+supplies+a+deterministic-history+witness.+Run+the+repository+Lean+checker+on+LiteralNoise.lean+for+the+general+exact+counterexample+under+the+printed+conditions.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21572-spec-audit-lagged-noise-moments?expand=1&title=%5BFORM-21572%5D+Spec+audit%3A+Specify+the+lagged+noise+moments+needed+for+stability) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/a0da03313c3e3df23aec8406e0ca71ef8f2f8e5f/submissions/solutions/FORM-21572/aghilliotti-spec-audit-lagged-noise-moments.json)

## Title

~~~text
[FORM-21572] Spec audit: Specify the lagged noise moments needed for stability
~~~

## Description

~~~markdown
## Contribution

- **Type:** spec_audit
- **Problem:** FORM-21572
- **Submission file:** submissions/solutions/FORM-21572/aghilliotti-spec-audit-lagged-noise-moments.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36, Mathlib

### Summary
Identifies the lagged conditional noise moments missing from Eq. (1.2) and needed in Appendix A.3. An exact counterexample under the printed marginal moments shows why the specification must disambiguate the noise law.

## Checklist (all PRs)
- [x] Submission layout follows repository rules.
- [x] Local CLI and PR-diff checks passed.
- [x] Public handle only.
- [x] Artifacts stay in the problem folder.
- [x] Problem brief and known dead ends reviewed.
- [x] Verifiers, tools, scripts, schemas and workflows unchanged.

### Spec audit
- [x] Spec loophole documented.
- [x] Proposed fix supplied.

## Notes for the maintainer
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21572/artifacts/aghilliotti-spec-audit-lagged-noise-moments/LiteralNoise.lean`. Eq. (1.2) gives marginal moments. Appendix A.3 uses conditional moments at the lag. AUDIT.md proposes exact replacement hypotheses and supplies a deterministic-history witness. Run the repository Lean checker on LiteralNoise.lean for the general exact counterexample under the printed conditions.

Credited contributor @aghilliotti.
~~~
