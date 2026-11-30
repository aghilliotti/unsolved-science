# [FORM-20580] Solution: Show Ulm invariants cannot determine discrimination

**Proof-scope review hold.** Lean covers the rank and first-Ulm arguments and the case p=2. The claimed comparison across all Ulm layers remains in the written proof.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/dcc047b0e96f5368a318be6abc5a43321601bf55) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/dcc047b0e96f5368a318be6abc5a43321601bf55/submissions/solutions/FORM-20580/aghilliotti-discrimination-ulm-invariants.json)

## Title

~~~text
[FORM-20580] Solution: Show Ulm invariants cannot determine discrimination
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20580
- **Submission file:** submissions/solutions/FORM-20580/aghilliotti-discrimination-ulm-invariants.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36

### Summary
Answers Fine–Rosenberger D2 negatively: for every prime, two reduced abelian p-groups have identical Ulm invariants and cardinality, but exactly one is discriminating. Gives an endomorphism criterion and an Ulm-tail criterion for countable torsion groups.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20580/artifacts/aghilliotti-discrimination-ulm-invariants/UlmDiscrimination.lean`. Corner Thm. 6.1 supplies the host. Lean checks the p=2 obstruction, padding and direct sum. Ulm quotients and the all-prime comparison are written. The 2014 chapter was inaccessible.

Credited contributor @aghilliotti.
~~~
