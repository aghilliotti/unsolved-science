# [FORM-20128] Solution: Refute the convex-partition variance bound in Conjecture 26

**Read-only review copy.** Upstream main advanced during the readiness check. The form remains on hold for a current-base replay.

Fork head `2200271e232ecd32ea0cdfd81c0f45bf341d333b` passed the merge replay against upstream `35a7da72a5159124371838f8afd40661c5aafb13` at 2026-11-30 12:36 UTC.

[Verify submissions & catalog](https://github.com/aghilliotti/unsolved-science/actions/runs/46417300515) · [Lean 4 formal verification](https://github.com/aghilliotti/unsolved-science/actions/runs/46417305806)

[PR #1803](https://github.com/Okidoki9903/unsolved-science/pull/1803) audits Theorems 15–16 on log-concave diameter isoperimetry. This result disproves the distinct Conjecture 26.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/2200271e232ecd32ea0cdfd81c0f45bf341d333b/submissions/solutions/FORM-20128/aghilliotti-convex-partition-variance.json)

## Title

~~~text
[FORM-20128] Solution: Refute the convex-partition variance bound in Conjecture 26
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20128
- **Submission file:** submissions/solutions/FORM-20128/aghilliotti-convex-partition-variance.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36.0, Python 3

### Summary
Disproves Vempala’s 2010 Conjecture 26. A finite convex partition of each product exponential law or uniform simplex in dimension 2n amplifies mean largest conditional variance by at least H(2n)^2/6.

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
From the artifact directory run `python3 verify.py`. Written proof identifies the laws. Lean checks the cells, moments and divergence. Chapter 22 uses fixed-pair splits. Ordinary KLS is separate. #1803 audits Thms 15–16.

Credited contributor @aghilliotti.
~~~
