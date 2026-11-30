# The sharp prefix-to-factor bound for palindromic length

Let PL(v) be the least number of palindromes whose concatenation is the finite word v, with PL(ε) = 0. Suppose every prefix of a finite or one-sided infinite word w has palindromic length at most n, where n is a positive integer. Then every finite factor y of w satisfies PL(y) ≤ 2n − 1. Thus the equality at 2n in Néraud’s Question 3.6.17.2 is impossible. Saarela gives examples attaining 2n − 1 for n ≥ 2 over alphabets of size 2n − 2. At n = 1 any nonempty constant word attains the bound.

## Proof

Write x y for the prefix of w ending at the occurrence of y under consideration. Choose a factorization x y = p₁ ··· pₘ into m = PL(x y) ≤ n nonempty palindromes. An empty y satisfies the conclusion. If y begins at a boundary of the factorization, it is a concatenation of at most m ≤ 2n − 1 of its blocks.

Otherwise let pⱼ be the palindrome cut by the start of y, and let u be the nonempty suffix of pⱼ that begins there. Its reversal uᴿ is a prefix of pⱼ. In particular A uᴿ is an initial prefix of w, where A = p₁ ··· pⱼ₋₁. The two prefix bounds are

- PL(A) ≤ j − 1, by the chosen factorization.
- PL(A uᴿ) ≤ n, by the hypothesis.

Saarela’s Lemma 6 gives PL(uᴿ) ≤ PL(A) + PL(A uᴿ) ≤ j − 1 + n. Reversal preserves palindromic length. The remainder of y consists of the m − j full palindromes after pⱼ. Therefore

**PL(y) ≤ (j − 1 + n) + (m − j) = n + m − 1 ≤ 2n − 1.**

Only the finite prefix x y appears in the construction, so the same argument applies to infinite w. Saarela’s Example 9 supplies the matching lower bound with a periodic infinite word for every n ≥ 2. A sufficiently long finite prefix contains the same witness factor and inherits the bound on all prefixes.

## Verification

`PalindromicWidth.lean` proves the new upper bound for arbitrary alphabets and both finite and infinite words, including the list concatenation, reversal, and prefix-subtraction lemmas used in the proof. `AtMost n v` means a concatenation of at most n reversal-invariant lists. Allowing empty blocks is equivalent to the ordinary definition by deletion. The infinite-word theorem uses finite indexed segments of a sequence. The matching example is prior work credited to Saarela.

Run the repository's pinned checker from its root.

```sh
python tools/lean_check.py --require-compile submissions/solutions/FORM-20735/artifacts/aghilliotti-palindromic-factor-width/PalindromicWidth.lean
```

## References

- Jean Néraud, *Conferences WORDS, years 1997–2017: Open Problems and Conjectures*, BEATCS 125 (2018), §3.6, Question 3.6.17.2. [Publisher PDF](https://bulletin.eatcs.org/index.php/beatcs/article/download/540/533)
- Aleksi Saarela, *Palindromic Length in Free Monoids and Free Groups*, WORDS 2017, Lemmas 5–6, Theorem 7, Example 9 and §8. [Author PDF](https://amsaar.gitlab.io/articles/sa17words.pdf)
- The later arXiv:2609.17027 result concerns the distinct free-group algorithm question 3.6.17.5. Catalog PR #1857 addresses the distinct common rich superword question 2.4.17.3. [Free-group algorithm](https://arxiv.org/abs/2609.17027) · [Catalog PR #1857](https://github.com/Okidoki9903/unsolved-science/pull/1857)
- Josef Rukavicka’s September 2026 preprint, §1, cites Saarela’s 2n upper bound while considering the different question of a positive density of prefixes of bounded palindromic length. [arXiv:2609.15146](https://arxiv.org/abs/2609.15146)
