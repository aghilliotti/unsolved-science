# [FORM-21276] Solution: Permutation over all extensions

**Proof-scope review hold.** The radicial descent and completeness steps remain in the written proof.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/87afe9a2301d45c804b4994450a94bb7b70355d0) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/87afe9a2301d45c804b4994450a94bb7b70355d0/submissions/solutions/FORM-21276/aghilliotti-all-extension-permutation.json)

## Title

~~~text
[FORM-21276] Solution: Permutation over all extensions
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21276
- **Submission file:** submissions/solutions/FORM-21276/aghilliotti-all-extension-permutation.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36, Python exact

### Summary
For an n-variable polynomial of degree at most D, the first (D+1)^(2n)+1 extension degrees suffice to test balance over every finite extension, via characteristic-polynomial identities over the base field. In two variables, the balanced polynomials are exactly the first coordinates of finite surjective radicial maps of the plane defined over the original field.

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
From the artifact directory run `python3 verify_examples.py`. From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21276/artifacts/aghilliotti-all-extension-permutation/ExtensionTest.lean`. Lean checks the determinant test under the written bridges.

Credited contributor @aghilliotti.
~~~
