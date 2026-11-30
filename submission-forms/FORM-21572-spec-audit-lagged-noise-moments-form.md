# [FORM-21572] Spec audit: Specify the lagged noise moments needed for stability

**Upstream base recheck pending.** The saved form below is for reference until the current-base check passes.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/a0da03313c3e3df23aec8406e0ca71ef8f2f8e5f/submissions/solutions/FORM-21572/aghilliotti-spec-audit-lagged-noise-moments.json)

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
