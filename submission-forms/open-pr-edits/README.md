# Update descriptions on existing open pull requests

Copy the Markdown from the replacement page. On the existing pull request, open the menu on the first description, choose **Edit**, paste, and save.

You can also download [apply_descriptions.py](apply_descriptions.py) and run `python3 apply_descriptions.py --apply` in a shell where GitHub CLI is already signed in as `aghilliotti`. Running it without `--apply` previews each update. Pass PR numbers after the flags to limit the update. It checks the original description and head before writing, skips changed PRs, and reads back each saved body.

Bulk submission is paused while we check whether each artifact verifies the full claim in its problem brief and migrate affected branches to change only `submissions/`. Discard earlier downloads of the batch opener. Use the current forms index to confirm that a branch is ready. [Current forms index](https://github.com/aghilliotti/unsolved-science/tree/forms/individual-submissions/submission-forms)

| Open pull request | Description update | Replacement text |
|---|---|---|
| [#741](https://github.com/Okidoki9903/unsolved-science/pull/741) · [FORM-21566] Disprove Conjectures 3 and 4 on additive functions at shifted primes | Restore the truncated counterexample and its Lean reproduction command. | [Copy description](PR-741.md) |
| [#772](https://github.com/Okidoki9903/unsolved-science/pull/772) · [MATH-10162] Certify the 499-triangle bound for every single-line replacement | Fill in the blank template and identify the bound as a local result for one 40-line arrangement. | [Copy description](PR-772.md) |
| [#775](https://github.com/Okidoki9903/unsolved-science/pull/775) · [FORM-20694] Give a 72-point proof for monochromatic unit squares in four dimensions | Fill in the blank template and explain the alternate proof of Open Problem 6.15. | [Copy description](PR-775.md) |
| [#823](https://github.com/Okidoki9903/unsolved-science/pull/823) · [MATH-10002.M1] Formalize the four Clay Navier–Stokes alternatives | Add the milestone checklist, statement scope, and exact verification commands. | [Copy description](PR-823.md) |
| [#635](https://github.com/Okidoki9903/unsolved-science/pull/635) · [ARXC-30142] Certify exact distances for four cases of the binary BCH family | Confirm the artifact location and link the BCH distance evidence. | [Copy description](PR-635.md) |
| [#638](https://github.com/Okidoki9903/unsolved-science/pull/638) · [MATH-10261] Determine the minimum order of a line-graph counterexample | Confirm the artifact location and link the minimum-order proof. | [Copy description](PR-638.md) |
| [#640](https://github.com/Okidoki9903/unsolved-science/pull/640) · [ARXM-30043] Verify separable permutation Möbius extrema through length 14 | Confirm the artifact location and link the enumeration results. | [Copy description](PR-640.md) |
| [#987](https://github.com/Okidoki9903/unsolved-science/pull/987) · [ASTR-10052.M2] Certify a radiation decoder in a finite Page model | Restore the milestone checklist, exact rational result and reproduction instructions. | [Copy description](PR-987.md) |
| [#1123](https://github.com/Okidoki9903/unsolved-science/pull/1123) · [FORM-20408] Solution: Exclude a proposed vertex of the four-dimensional torus coloring region | Restore the full verification notes and credit. | [Copy description](PR-1123.md) |
| [#1258](https://github.com/Okidoki9903/unsolved-science/pull/1258) · [ARXC-30050] Solution: Determine the sharp P-gadget sizes in Gutin–Kim Conjecture 3.1 | Restore the full verification notes and credit. | [Copy description](PR-1258.md) |
| [#1126](https://github.com/Okidoki9903/unsolved-science/pull/1126) · Submit MATH-10088.M2 (collatz-short-cycle-certificates) | Restore the full verification notes and credit. | [Copy description](PR-1126.md) |
| [#1256](https://github.com/Okidoki9903/unsolved-science/pull/1256) · [ARXM-30037] Solution: Prove Minkowski indecomposability of every FFS3 realization | Pin the reviewed submission-only head and reproduction commands. | [Copy description](PR-1256.md) |
| [#1254](https://github.com/Okidoki9903/unsolved-science/pull/1254) · [FORM-21183] Solution: Classify Coman’s Fermat Conjectures 21–24 under both conventions | Pin the reviewed submission-only head and reproduction commands. | [Copy description](PR-1254.md) |
| [#1251](https://github.com/Okidoki9903/unsolved-science/pull/1251) · [FORM-20756] Solution: Disprove Skaskiv and Zadorozhna’s sharp constant conjecture | Pin the reviewed submission-only head and reproduction commands. | [Copy description](PR-1251.md) |
| [#1248](https://github.com/Okidoki9903/unsolved-science/pull/1248) · [FORM-20656] Solution: Prove that all infinite cardinals occur as group packing numbers | Pin the reviewed submission-only head and reproduction commands. | [Copy description](PR-1248.md) |
| [#979](https://github.com/Okidoki9903/unsolved-science/pull/979) · [MATH-10002.M2] Prove global regularity for periodic Fourier shear data | Pin the reviewed submission-only head and reproduction commands. | [Copy description](PR-979.md) |
| [#976](https://github.com/Okidoki9903/unsolved-science/pull/976) · [CS-10004.M2] Verify a conditional barrier for factoring threshold decisions | Pin the reviewed submission-only head and reproduction commands. | [Copy description](PR-976.md) |
| [#975](https://github.com/Okidoki9903/unsolved-science/pull/975) · [CS-10005.M2] Prove a classical generic-group bound for discrete logarithms | Pin the reviewed submission-only head and reproduction commands. | [Copy description](PR-975.md) |

Waiting for reviewed submission-only heads on [#984](https://github.com/Okidoki9903/unsolved-science/pull/984), [#1246](https://github.com/Okidoki9903/unsolved-science/pull/1246). Hold the previous copy drafts.
