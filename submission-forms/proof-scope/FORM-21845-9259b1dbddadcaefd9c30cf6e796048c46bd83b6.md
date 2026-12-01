# [FORM-21845] Solution: A nontrivial analytic deformation of the resolved conifold

**Proof-scope review hold.** The current record identifies a Markdown manuscript as its proof. Under upstream’s machine-checked solution credit rule this head would earn 0 solution points. Verify the full theorem against a qualifying proof or registered verifier before requesting solution credit. [Credit rule](https://github.com/Okidoki9903/unsolved-science/commit/86a8b86c).

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/9259b1dbddadcaefd9c30cf6e796048c46bd83b6) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/9259b1dbddadcaefd9c30cf6e796048c46bd83b6/submissions/solutions/FORM-21845/aghilliotti-w1-radial-deformation.json)

## Title

~~~text
[FORM-21845] Solution: A nontrivial analytic deformation of the resolved conifold
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21845
- **Submission file:** submissions/solutions/FORM-21845/aghilliotti-w1-radial-deformation.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Mathlib

### Summary
Question 10 has an affirmative answer under Definition 6. An explicit holomorphic submersion is globally smoothly trivial over the disc. Its central fiber is the resolved conifold W1, and bounded holomorphic functions distinguish every noncentral fiber from W1.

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
Extends Buchweitz–Flenner Ex. 3.4.20 from the plane to W1 under Def. 6. Written atlas proof and Lean checks. From root run python tools/lean_check.py --require-compile submissions/solutions/FORM-21845/artifacts/aghilliotti-w1-radial-deformation/AtlasRadial.lean.

Credited contributor @aghilliotti.
~~~
