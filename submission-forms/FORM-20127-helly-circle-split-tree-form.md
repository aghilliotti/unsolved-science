# [FORM-20127] Solution: Characterize Helly circle split composition

**Upstream base recheck pending.** The saved form below is for reference until the current-base check passes.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/1d477479534fdaa50a4e8d36c5828e38abcb002e/submissions/solutions/FORM-20127/aghilliotti-helly-circle-split-tree.json)

## Title

~~~text
[FORM-20127] Solution: Characterize Helly circle split composition
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20127
- **Submission file:** submissions/solutions/FORM-20127/aghilliotti-helly-circle-split-tree.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Python exact

### Summary
Answers Durán–Grippo–Safe Problem 8. Split composition preserves Helly circle graphs exactly when the two marker neighborhoods have no opposing adjacent and nonadjacent pairs.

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
Run python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20127/artifacts/aghilliotti-helly-circle-split-tree/SplitComposition.lean. It checks the full arbitrary-graph diamond criterion. The written proof uses the published Bouchet and Daligault–Gonçalves–Rao bridges. The tree corollary is supplemental.

Credited contributor @aghilliotti.
~~~
