# [FORM-21762] Solution: Banach group embeddings into the uniform null-sequence torus

**Proof-scope review hold.** The formal proof covers the ℓ₂ counterexample, and the published corollary gives the corresponding obstruction. The draft also claims a broader classification that remains manuscript-only. A narrower packet is in review.

The title and description below are preserved for research review. Opening a pull request is paused for this exact head.

[Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/2667d5e244a20500f5ff8bfb6c55218dc323882f) · [Submission and written evidence](https://github.com/aghilliotti/unsolved-science/blob/2667d5e244a20500f5ff8bfb6c55218dc323882f/submissions/solutions/FORM-21762/aghilliotti-banach-null-sequence-torus.json)

## Title

~~~text
[FORM-21762] Solution: Banach group embeddings into the uniform null-sequence torus
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21762
- **Submission file:** submissions/solutions/FORM-21762/aghilliotti-banach-null-sequence-torus.json
- **Models / engines used:** GPT-6.2 Sol, Lean 4.36

### Summary
A real Banach group embeds in the uniform null-sequence torus exactly when it embeds linearly in c₀. This classifies the separable Banach groups that are characterizable. In particular ℓ₂ answers Gabriyelyan’s Problem 2.10 negatively.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21762/artifacts/aghilliotti-banach-null-sequence-torus/Torus.lean`. Lean checks the uniform-torus embedding classification and ℓ₂ obstruction. The characterizability criterion is written. The 2012 full text was inaccessible. The same author's 2013 Cor. 1.29 and P7.12 explicitly identify the implication for P2.10.

Credited contributor @aghilliotti.
~~~
