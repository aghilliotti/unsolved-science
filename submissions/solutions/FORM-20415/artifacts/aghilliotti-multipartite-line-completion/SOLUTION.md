# Line completion numbers of complete multipartite graphs

Bagga and Beineke list eight conjectured formulas for nearly equal tripartite graphs in Section 3 and conjecture that their Theorems 3.8 and 3.9 extend to complete multipartite graphs. All eight formulas hold, and both extensions hold for any number of parts. Source Theorem 3.8 already proves the all-even tripartite case, which includes Conjecture 1. Source Theorem 3.9 proves the equal-odd term of Conjecture 8. The other two terms in Conjecture 8 repeat the cases in Conjectures 3 and 4, and the second term in Conjecture 7 repeats Conjecture 5. [Bagga and Beineke, *New results and open problems in line graphs*, §3, pp. 188–190](https://doi.org/10.1080/09728600.2022.2093146)

Let r ≥ 2 be the number of parts, let n = (n₁,…,nᵣ) have positive integer entries, and write Q(a) = Σ_{i<j} aᵢaⱼ. Define

    β(n) = max_{0 ≤ aᵢ ≤ nᵢ, aᵢ integers} min{Q(a), Q(n−a)}.

Thus β is the largest common number of edges attainable in two induced subgraphs on disjoint vertex sets. Two such sets can always be extended to a partition of the vertices without decreasing either edge count.

## From vertex splits to super line graphs

The index-p super line graph has the p-edge subsets as its vertices, with distinct subsets adjacent when they have respective distinct incident edges in the original graph. Let 1 ≤ p ≤ |E|. A vertex split with at least p edges per side gives two nonadjacent p-edge subsets.

Conversely, suppose X and Y are nonadjacent distinct p-edge subsets. Let c = |X ∩ Y|. Their common edges form a matching, and none of its endpoints lies in an edge of X ∖ Y or Y ∖ X. The two latter sets have disjoint supports and p−c ≥ 1 edges each. For each common edge, assign one endpoint to each support. Every newly assigned vertex is adjacent to at least one endpoint of any fixed edge already on its side, because the two endpoints of that fixed edge lie in different parts. This supplies at least c distinct additional edges to each side. Thus β(n) ≥ p. Thus the super line graph is complete exactly when p > β(n). Since two disjoint induced sides use disjoint edges, β(n) ≤ floor(|E|/2). The graph has at least one edge, so the least available complete index is β(n)+1. Bagga and Beineke already express the tripartite problem using this split optimum. The argument above proves the equivalence for any number of parts, including the case of overlapping edge subsets. Gutiérrez and Lladó had identified the same split optimum with the edge-residual number and established this equivalence for graphs of minimum degree at least half their order. For complete bipartite graphs their proof already handles common edges by replacing each with two disjoint edges. They also computed the two-part cases of both extensions. Their density hypothesis need not hold for an unbalanced complete multipartite graph. [Gutiérrez and Lladó, Ars Combinatoria 63 (2002), Theorems 5, 10 and 11](https://combinatorialpress.com/article/ars/Volume%20063/volume-63-paper-5.pdf)

## All eight tripartite formulas

In a partition of N vertices into two sides, the smaller side has at most M = floor(N/2) vertices. For r parts the largest edge count of an r-partite graph on M vertices is tᵣ(M), the count for r balanced part sizes, with empty parts allowed. For fixed total M, the identity 2Q(a) = M² − Σ aᵢ² proves this by transferring a vertex from a part to another part that is smaller by at least two. The bound is nondecreasing with M. Thus β(n) ≤ tᵣ(floor(N/2)). For r = 3, t₃(M) = floor(M²/3).

The following splits attain that bound in seven cases. A row specifies the side a, with the other side n−a. The last column gives the smaller of their edge counts.

| Conjecture | Part sizes n | Side a | β(n) |
| --- | --- | --- | --- |
| 1 | (2k, 2k, 2k) | (k, k, k) | 3k² |
| 2 | (2k, 2k, 2k+1) | (k, k, k) | 3k² |
| 3 | (2k, 2k+1, 2k+2) | (k, k, k+1) | 3k²+2k |
| 4 | (2k, 2k+1, 2k+1) | (k, k, k+1) | 3k²+2k |
| 5 | (2k+1, 2k+2, 2k+2) | (k, k+1, k+1) | 3k²+4k+1 |
| 6 | (2k+1, 2k+2, 2k+3) | (k, k+1, k+2) | 3k²+6k+2 |
| 7 | (2k+1, 2k+1, 2k+2) | (k, k+1, k+1) | 3k²+4k+1 |
| 8 | (2k+1, 2k+1, 2k+1) | (k, k, k+1) | 3k²+2k |

In case 6 the general bound is 3(k+1)². A side smaller than 3(k+1) has strictly fewer than that many edges. If both sides attain the bound, both have exactly 3(k+1) vertices and must have all three parts of size k+1 by the equality condition in the square-sum argument. Their parts would sum to (2k+2, 2k+2, 2k+2), contrary to the specified sizes. The integer upper bound drops by at least one, which is exactly what the exhibited split attains.

## Both extensions to any number of parts

**All part sizes even.** For nonnegative real vectors a,b set A = Σaᵢ, B = Σbᵢ, u = ‖a‖₂, v = ‖b‖₂. We have A ≥ u and B ≥ v. The Euclidean triangle inequality and the identity

    (AB − uv)² − (A² − u²)(B² − v²) = (Av − Bu)²

give

    sqrt(2Q(a+b))
    ≥ sqrt((A+B)² − (u+v)²)
    ≥ sqrt(A² − u²) + sqrt(B² − v²).

Here the second inequality follows by squaring the two nonnegative sides and using AB−uv ≥ 0. Thus for any split n = a+b we have sqrt(Q(n)) ≥ 2 sqrt(min{Q(a),Q(b)}). If every nᵢ is even, choosing a=b=n/2 attains equality. This gives β(2c₁,…,2cᵣ) = Σ_{i<j} cᵢcⱼ for all positive integers cᵢ.

**All parts equal and odd.** If nᵢ = 2k+1 for each i, put k+1 vertices from each of floor(r/2) parts and k from each other part in side a. The complementary side has the reverse counts. Both sides are balanced, and the smaller has M = floor(r(2k+1)/2) vertices. Hence β(2k+1,…,2k+1) = tᵣ(M). For r=3 this reduces to k(3k+2), as in Theorem 3.9. For explicit integer evaluation, tᵣ(M) = binom(M,2) − (r−s)binom(q,2) − s binom(q+1,2) when M = rq+s and 0 ≤ s < r.

## Reproduction

`Completion.lean` proves every split optimum in the table and both extensions. Its `tripartite_formulas` gives the universal upper bounds and exact attainable witnesses for all k. Its `equal_odd_optimum` and `all_even_optimum` prove the instances for arbitrary numbers of parts using the doubled integer edge count 2Q. The equivalence between this split optimum and the super line graph is the separate written proof above.

From the repository root run

```sh
python tools/lean_check.py --require-compile submissions/solutions/FORM-20415/artifacts/aghilliotti-multipartite-line-completion/Completion.lean
python3 submissions/solutions/FORM-20415/artifacts/aghilliotti-multipartite-line-completion/verify.py
```

The Python verifier checks 191 formula instances by exhaustive vertex-split counts and directly checks the line completion number on 23 small graphs.
