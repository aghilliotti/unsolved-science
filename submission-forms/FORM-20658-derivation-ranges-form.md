# [FORM-20658] Solution: Exact ranges for generalized finite operator pairs

**Read-only review copy.** Upstream main advanced during the readiness check. The form remains on hold for a current-base replay.

Fork head `6f3312f848a68ee7474f4671393f74e45c9dcae3` passed the merge replay against upstream `35a7da72a5159124371838f8afd40661c5aafb13` at 2026-11-30 12:36 UTC.

[Verify submissions & catalog](https://github.com/aghilliotti/unsolved-science/actions/runs/46416079865) · [Lean 4 formal verification](https://github.com/aghilliotti/unsolved-science/actions/runs/46416079999)

[PR #2039](https://github.com/Okidoki9903/unsolved-science/pull/2039) is a merged specification audit proposing archival. It added the audit record. The stated derivation results are separate.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/6f3312f848a68ee7474f4671393f74e45c9dcae3/submissions/solutions/FORM-20658/aghilliotti-derivation-ranges.json)

## Title

~~~text
[FORM-20658] Solution: Exact ranges for generalized finite operator pairs
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20658
- **Submission file:** submissions/solutions/FORM-20658/aghilliotti-derivation-ranges.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36, Mathlib

### Summary
Answers Mecheri's §4 questions. The algebra α(f) is self-adjoint only for f=0. A scalar family gives the exact distance to the derivation range and the joint range of the adjoint-related pair. Explicit infinite-dimensional examples disprove Question 4.2 and both implications between Question 4.3(1) and (3).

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20658/artifacts/aghilliotti-derivation-ranges/RangePair.lean`. Lean checks exact Hilbert operator distances and joint ranges. Written proof classifies α(f), explains normality, and specifies the generated-pair bracket convention. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
