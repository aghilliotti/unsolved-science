# [FORM-21786] Solution: Determine the carries and base divisibility of symmetric palintiples

**Upstream base recheck pending.** The saved form below is for reference until the current-base check passes.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/7b29ff47c6b36028017342d2c87b1ad86718ad3b/submissions/solutions/FORM-21786/aghilliotti-symmetric-palintiple-carries.json)

## Title

~~~text
[FORM-21786] Solution: Determine the carries and base divisibility of symmetric palintiples
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21786
- **Submission file:** submissions/solutions/FORM-21786/aghilliotti-symmetric-palintiple-carries.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib

### Summary
Resolves Holt’s two symmetric-carry questions: every symmetric palintiple has base divisible by the multiplier plus one and all carries equal zero or the multiplier minus one.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21786/artifacts/aghilliotti-symmetric-palintiple-carries/SymmetricCarries.lean`. Lean finite_symmetric_palintiple derives carry bounds and checks reflected indexing for the full source claims. Merged #721 is the prior spec audit and distinguishes the 1089 theorem.

Repository checks passed. This problem has no registered verifier. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
