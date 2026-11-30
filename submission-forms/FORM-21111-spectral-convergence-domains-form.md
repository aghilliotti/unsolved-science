# [FORM-21111] Solution: Planar polynomial disproves eventual spectral convergence domain inclusion in Problem 2.4

**Upstream base recheck pending.** The saved form below is for reference until the current-base check passes.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/55583f33d06e0dfd70b382b8f30eced0e39322c6/submissions/solutions/FORM-21111/aghilliotti-spectral-convergence-domains.json)

## Title

~~~text
[FORM-21111] Solution: Planar polynomial disproves eventual spectral convergence domain inclusion in Problem 2.4
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21111
- **Submission file:** submissions/solutions/FORM-21111/aghilliotti-spectral-convergence-domains.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36, Python exact

### Summary
Answers Berinde–Mărușter–Rus Problem 2.4 negatively. A planar polynomial has a fixed point with strictly decreasing spectral radii of the iterate derivatives, while a point on a two-cycle belongs to every odd convergence domain and to no even one.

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
From the artifact directory run `python3 verify.py`. Python checks 16 exact odd-even pairs. Lean proves the counterexample for every iterate. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
