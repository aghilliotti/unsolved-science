# [FORM-20821] Solution: Faithful finite-type criterion for tau-Prüfer rings

**Proof-scope review hold.** The equivalence with the Gabriel-filter and localization conditions remains in the written proof.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/980d4ae3fc4facd808c24386d88e8d7d64b5e3d9) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/980d4ae3fc4facd808c24386d88e8d7d64b5e3d9/submissions/solutions/FORM-20821/aghilliotti-tau-prufer-criteria.json)

## Title

~~~text
[FORM-20821] Solution: Faithful finite-type criterion for tau-Prüfer rings
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20821
- **Submission file:** submissions/solutions/FORM-20821/aghilliotti-tau-prufer-criteria.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36.0

### Summary

For a faithful finite-type torsion theory on a commutative ring, every torsion-free module is flat exactly when its Gabriel quotient is von Neumann regular and each finitely generated ideal extending to the unit ideal is projective. Gives criteria for the three named torsion theories.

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
The manuscript proves Problem 11.2 and credits Evans's earlier hull result. Replay `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20821/artifacts/aghilliotti-tau-prufer-criteria/TauPrufer.lean`. Lean checks denominator algebra and the commutative matrix criterion under a closure interface. The Gabriel-filter, localization and named-radical steps are written.

Credited contributor @aghilliotti.
~~~
