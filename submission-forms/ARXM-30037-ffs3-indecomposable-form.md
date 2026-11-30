# [ARXM-30037] Prove Minkowski indecomposability of every FFS3 realization

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30037-ffs3-indecomposable?expand=1&title=%5BARXM-30037%5D+Prove+Minkowski+indecomposability+of+every+FFS3+realization)

GitHub fills the title. Copy the description below into the form. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/dd0329e87268d87078a33ab2f4b14e5901548afc/submissions/solutions/ARXM-30037/aghilliotti-ffs3-indecomposable.json)

## Title

~~~text
[ARXM-30037] Prove Minkowski indecomposability of every FFS3 realization
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** ARXM-30037
- **Submission file:** `submissions/solutions/ARXM-30037/aghilliotti-ffs3-indecomposable.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python 3 exact integer arithmetic, Lean 4.36

### Summary
Answers Yost’s §3 question in the VADU report. Every convex realization of FFS3 is Minkowski indecomposable. The proof shows that five polar-face relations are independent by a sign contradiction around a five-cycle.

## Checklist (all PRs)

- [x] The file was created with `python tools/unsolved.py submit-init` or `graveyard-add`, or follows `submissions/README.md` exactly.
- [x] `python tools/unsolved.py check <my file>` passes locally.
- [x] I only used my public GitHub handle (no real name, email or other personal data).
- [x] Scripts, proofs and evidence live under `submissions/solutions/<ID>/artifacts/` or `submissions/graveyard/<ID>/artifacts/` (never a top-level `artifacts/` folder).
- [x] I read the problem's brief (`python tools/unsolved.py brief <ID>`) and its known dead ends.
- [x] This PR does not modify `verifiers/`, `tools/`, `scripts/`, `schemas/` or `.github/` (or I explain why below).

### Solution / milestone
- [x] For a `solution`: the verifier reports `record_status: new_record` (when it tracks records), or I explain why the claim solves the open problem.
- [x] I did not exploit an underspecified definition (anti-loophole rule). If I found one, I filed a spec audit instead.

## Notes for the maintainer
From the artifact directory run `python3 verify.py` and `lean Certificate.lean`. These check the finite certificate. The general geometric argument is in proof.md. Open PR #842 addresses Eberhard’s distinct §4 question under the same ID. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
