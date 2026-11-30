# [FORM-20701] Solution: Super edge-magic labels for Swita’s even-square cycle books

**Upstream base recheck pending.** The saved form below is for reference until the current-base check passes.

[Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/acb1cf2abfd91bb1ef3a690f95ce2a44a34c6470/submissions/solutions/FORM-20701/aghilliotti-even-cycle-book-labels.json)

## Title

~~~text
[FORM-20701] Solution: Super edge-magic labels for Swita’s even-square cycle books
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20701
- **Submission file:** submissions/solutions/FORM-20701/aghilliotti-even-cycle-book-labels.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib 4.36.0, Python 3

### Summary
Solves Swita et al.'s Problem 1. Every mixed cycle book with 2r square pages and b triangular pages has a super edge-magic total labeling when r,b are positive. The explicit magic constant is 11r+3b+6.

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
Run python3 verify.py in the artifact directory. Lean book_super_edge_magic proves both label bijections and all totals on the actual source graph. PR #957 treats odd-square Problem 2. Showcase feed regenerated.

Credited contributor @aghilliotti.
~~~
