# [FORM-20408] Exclude a proposed vertex of the four-dimensional torus coloring region

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20408-torus-prime-gap?expand=1&title=%5BFORM-20408%5D+Exclude+a+proposed+vertex+of+the+four-dimensional+torus+coloring+region)

GitHub fills the title. Copy the description below into the form. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/1f9699c2b37ae55559c782dc3ff49f68af05bb6f/submissions/solutions/FORM-20408/aghilliotti-torus-prime-gap.json)

## Title

~~~text
[FORM-20408] Exclude a proposed vertex of the four-dimensional torus coloring region
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20408
- **Submission file:** `submissions/solutions/FORM-20408/aghilliotti-torus-prime-gap.json`
- **Models / engines used:** GPT-6.2 Sol (medium), Python exact modular arithmetic, Lean 4.36

### Summary
Refutes the proposed convex hull in §6 of the Leader collection. The bound 80p_R − 64p_B ≤ 25 − 1/32^4 excludes (5/8, 25/64), including from the asymptotic region. The full region remains open. The argument also excludes independent exact r-covers when 2m+r is prime and r≥2, including (m,r)=(4,3).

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
Run `python3 verify_spectrum.py` in the artifact directory. Python and Lean check the finite 14,641-mode obstruction. SOLUTION.md proves the recurrence and quantitative gap. Repository checks passed. This problem has no registered verifier.

Credited contributor @aghilliotti.
~~~
