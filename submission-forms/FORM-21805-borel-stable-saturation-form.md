# [FORM-21805] Solution: Borel classification of the structurally stable saturation

**Proof-scope review hold.** Verification of the selection and saturation steps for the stated class is pending.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/105326ba741268a01092481d56088ef9e3779436) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/105326ba741268a01092481d56088ef9e3779436/submissions/solutions/FORM-21805/aghilliotti-borel-stable-saturation.json)

## Title

~~~text
[FORM-21805] Solution: Borel classification of the structurally stable saturation
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21805
- **Submission file:** submissions/solutions/FORM-21805/aghilliotti-borel-stable-saturation.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib

### Summary
Foreman's Question 1.5 has an affirmative answer. For every fixed compact smooth manifold, the diffeomorphisms topologically conjugate to a structurally stable diffeomorphism form a Borel set, and equality on the natural numbers classifies them up to conjugacy by homeomorphisms.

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
Foreman–Gorodetski proved countability on the stable locus. Pull back Borel ambient orbits. Lean checks the classification given Polish stabilizer quotients. From repository root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-21805/artifacts/aghilliotti-borel-stable-saturation/StableSaturation.lean`. Open #1853 concerns Cantor-minimal Question 1.6.

Credited contributor @aghilliotti.
~~~
