# [FORM-20735] Solution: The sharp 2n−1 bound on palindromic factor length

**Current-base revalidation underway.** Upstream [PR #2404](https://github.com/Okidoki9903/unsolved-science/pull/2404) changed the submission schema, catalog and verification workflow at `6a5cde34`. Checks against `82dd7acb` are historical. The exact packets remain available. Dot should open a packet once its [manifest status](dot-manifest.json) returns to READY FOR DOT.

**Ready for Dot.** Dot performs final review and opens the upstream PR.

Fork head `f222556ad01afdce9ed6a79c1d0535a44eef7d84` passed the merge replay against upstream `82dd7acb7e1ef3edb005567ecf5ba890182bf8f3` at 2026-11-30 18:31 UTC.

[PR #1857](https://github.com/Okidoki9903/unsolved-science/pull/1857) audits Question 2.4.17.3. This result answers the distinct Question 3.6.17.2 on palindromic factor width.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20735-palindromic-factor-width?expand=1&title=%5BFORM-20735%5D+Solution%3A+The+sharp+2n%E2%88%921+bound+on+palindromic+factor+length&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20735%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20735%2Faghilliotti-palindromic-factor-width.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+N%C3%A9raud%27s+Question+3.6.17.2+and+Saarela%27s+question+after+Theorem+7.+If+all+prefixes+of+a+finite+or+infinite+word+have+palindromic+length+at+most+n%E2%89%A51%2C+every+factor+has+palindromic+length+at+most+2n%E2%88%921.+Saarela%27s+published+Example+9+proves+sharpness+for+unrestricted+alphabets.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20735%2Fartifacts%2Faghilliotti-palindromic-factor-width%2FPalindromicWidth.lean%60.+N%C3%A9raud+%C2%A73.6+Q3.6.17.2%2C+Saarela+%C2%A73+and+%C2%A78.+Lean+proves+the+full+finite+and+infinite+upper+bound.+Sharpness+is+Saarela+Example+9.+Open+%231857+covers+the+distinct+Q2.4.17.3.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20735-palindromic-factor-width?expand=1&title=%5BFORM-20735%5D+Solution%3A+The+sharp+2n%E2%88%921+bound+on+palindromic+factor+length) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/f222556ad01afdce9ed6a79c1d0535a44eef7d84/submissions/solutions/FORM-20735/aghilliotti-palindromic-factor-width.json)

## Title

~~~text
[FORM-20735] Solution: The sharp 2n−1 bound on palindromic factor length
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-20735
- **Submission file:** submissions/solutions/FORM-20735/aghilliotti-palindromic-factor-width.json
- **Models / engines used:** GPT-6.2 Sol (medium), Lean 4.36

### Summary
Answers Néraud's Question 3.6.17.2 and Saarela's question after Theorem 7. If all prefixes of a finite or infinite word have palindromic length at most n≥1, every factor has palindromic length at most 2n−1. Saarela's published Example 9 proves sharpness for unrestricted alphabets.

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
From the repo root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20735/artifacts/aghilliotti-palindromic-factor-width/PalindromicWidth.lean`. Néraud §3.6 Q3.6.17.2, Saarela §3 and §8. Lean proves the full finite and infinite upper bound. Sharpness is Saarela Example 9. Open #1857 covers the distinct Q2.4.17.3.

Credited contributor @aghilliotti.
~~~
