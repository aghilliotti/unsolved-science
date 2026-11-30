# Minimizing the signed spectral radius of paired cycles

Belardo, Cioabă, Koolen and Wang ask immediately after Proposition 3.27 whether pairing equal-length odd cycles with opposite signs minimizes the spectral radius. Their statement does not specify how the cycles meet. For cacti consisting of such cycles, **no**. On the four-triangle cactus below, every paired signature has larger radius than an unpaired signature. When the cycles meet at a single common vertex, **yes**. We characterize all minimizing signatures on such bouquets, including mixtures of even and odd lengths. The related radius-bound question numbered 3.26 has a separate counterexample submission. [Belardo et al., §3.5, Proposition 3.27 and following text](https://arxiv.org/pdf/1907.04349v1) · [Published article](https://doi.org/10.26493/2590-9770.1286.d7b) · [Catalog contribution #750](https://github.com/Okidoki9903/unsolved-science/pull/750)

## A four-triangle counterexample for general cacti

Start with one central triangle, and attach one new triangle at each of its three vertices. Each attached triangle shares just its designated vertex with the central triangle. There are nine vertices and precisely four cycles, all of length three. Let the sign of a cycle be the product of its edge signs. In this graph, all assignments of cycle signs are possible. Two signatures with the same cycle signs are switching equivalent, since switching can make all the edges of a fixed spanning tree positive and the resulting nontree edge signs are then fixed by the cycles.

Negating all edges sends the symmetric adjacency matrix A to −A and preserves its spectral radius. It reverses all triangle signs, so we may assume the central triangle is positive. Switch so its three edges and each edge from a central vertex to one of its two attached vertices are positive. The edge between those two attached vertices has sign equal to that attached triangle's sign.

Set λ=8/3. The spectral radius is below λ exactly when both λI−A and λI+A are positive definite. For λI−A, eliminate the two noncentral vertices of each attached triangle by completing the square in the quadratic form. Their positive definite block is

    [ λ  −s ]
    [ −s  λ ]

where s is its cycle sign. The two couplings to the corresponding central vertex are both −1, so its remaining diagonal is λ−2/(λ−s). Thus the resulting 3 by 3 Schur matrix has off-diagonal entries −1 and diagonal entries 70/33 when s=−1 and 22/15 when s=+1.

If all three attached cycles are negative, the Schur matrix is (70/33)I−A(K₃), positive definite since the largest eigenvalue of A(K₃) is 2. For λI+A, equivalently λI−(−A), every cycle sign reverses. The three corrected diagonals are 22/15 and the central negative triangle has largest eigenvalue 1, since it switches to the all-negative triangle. So this Schur matrix is also positive definite. The radius is strictly below 8/3.

In every other normalized signature, at least one attached triangle is positive. The Schur matrix for λI−A then has quadratic form at the all-ones vector at most

    22/15 + 2(70/33) − 6 = −16/55 < 0.

Thus λI−A has a negative direction, and A has an eigenvalue greater than 8/3. The only optimal cycle-sign patterns have the central triangle opposite to all three attached triangles. Every partition of these four cycles into two opposite-sign pairs would require two positive and two negative cycles, so every paired signature is strictly suboptimal. The maximum degree is 4, so all the signings still have radius at most 4, below the 2√7 bound in the proposition.

## All minimizing signatures of a bouquet

A bouquet here is made of m simple cycles sharing one central vertex and otherwise vertex-disjoint. Write L_i for their lengths and s_i for their signs. For m≥2 the optimal signs are the following.

- Every even cycle is negative.
- For odd cycles, group together equal lengths and order the groups by increasing length. If every group has even size, give each group an equal number of positive and negative signs.
- Otherwise balance every group before the first odd-sized group. Give that first odd-sized group an excess of exactly one sign. Give every cycle in all later odd groups the opposite sign to this excess.

Both choices for the sign of the excess give the same spectral radius. These are all minimizers, with the individual cycles within each group interchangeable. For m=1, both signs minimize on an odd cycle, and only the negative sign minimizes on an even cycle. These single-cycle facts follow from the usual cycle eigenvalues 2 cos(2πj/L) in the positive case and 2 cos((2j+1)π/L) in the negative case, obtained by imposing periodic or antiperiodic boundary conditions on the cycle eigenvector. In particular, if the odd cycles have been arranged in pairs of equal length, giving the two members of every pair opposite signs is optimal on a bouquet.

### Reduction to a scalar objective

Switch along each path away from the center so that, for a cycle of length L, the L−1 noncentral vertices form a positive path P_k with k=L−1. Its two couplings to the center can be taken to be 1 and s. Let D_k(λ) be the characteristic polynomial of the unsigned path on k vertices. Then

    D_0(λ)=1,  D_1(λ)=λ,  D_(k+1)(λ)=λD_k(λ)−D_(k−1)(λ).

Every signed adjacency matrix A of the bouquet has spectral radius at least √(2m), the Euclidean norm of its column at the center. When m≥2 this bound is at least 2, and the center-deleted path blocks have spectral radius strictly below 2. Indeed, for the length k path the eigenvalues are 2 cos(jπ/(k+1)), j=1,…,k. Hence the matrix λI−A(P_k) is positive definite for every λ≥√(2m).

For each path, the two diagonal inverse entries at the endpoints are D_(k−1)(λ)/D_k(λ), by deleting an endpoint in the determinant. The inverse entry between the endpoints is 1/D_k(λ). For the latter, the cofactor of the opposite pair of endpoints has a triangular minor with k−1 diagonal entries −1, and its cofactor sign cancels that product. Therefore completion of the square for λI−A subtracts from the central diagonal the sum

    D(λ) + 2E_s(λ) + 2O_s(λ),

where

    D(λ)   = sum_i 2 D_(L_i−2)(λ) / D_(L_i−1)(λ),
    E_s(λ) = sum_(i even length) s_i / D_(L_i−1)(λ),
    O_s(λ) = sum_(i odd length)  s_i / D_(L_i−1)(λ).

Negating A preserves the even cycle signs and reverses the odd cycle signs, so its correction replaces O_s by −O_s. With the path blocks positive definite, both λI−A and λI+A are positive semidefinite exactly when

    λ − D(λ) − 2E_s(λ) − 2|O_s(λ)| ≥ 0.

They are both positive definite exactly when the inequality is strict. Consequently, if one signature has a strictly smaller E_s+|O_s| at every λ≥√(2m), it has strictly smaller spectral radius. Apply the displayed test at the radius of the larger-cost signature. Equal objective functions on this interval give equal radii. Every even cycle must be negative in an optimum, since changing such a cycle from positive to negative reduces E_s strictly at every λ in this interval and does not affect O_s.

### Optimizing the odd cycle signs

For m≥3 and λ≥√(2m),

    λ > √m + 1/√m.

Indeed m²−2m−1=(m−3)(m+1)+2>0, so 2m²>(m+1)². Now the recurrence shows D_(k+1)/D_k>√m for all k≥0. The starting ratio is λ, and if the current ratio is above √m then the next is λ minus its reciprocal, which is above λ−1/√m>√m. It follows that D_(k+2)/D_k>m for every k. In particular, the weights w_j=1/D_(L_j−1)(λ) for the distinct odd lengths L_1<L_2<⋯ satisfy w_j>m w_(j+1).

Let d_j be the excess of positive over negative cycles in the j-th group. These integers have the parity of their group sizes. Whenever the vector of excesses is nonzero, orient it by simultaneously changing all the odd signs if necessary so that its first nonzero entry is positive. The weighted sum of the oriented vector is then positive. The contribution of its first nonzero entry is at least its weight, while the later entries have total absolute contribution at most m times the next weight, which is strictly smaller.

For two distinct oriented vectors, the first differing entry differs by at least 2, because their parities agree. The later differences have absolute sum at most 2m. Thus the sign of their weighted-sum difference is the sign of that first differing entry. The minimum of |O_s(λ)| is obtained by the lexicographically least oriented vector, using the zero vector when possible. This gives exactly the stated rule. If m=2, a single odd petal contributes a fixed absolute weight. If both petals are odd, opposite signs give the absolute difference of their two positive weights, strictly below the sum. These observations give the same rule for m=2.

## Pairs attached at common vertices

The proposition's preceding discussion concerns cancellation to the matching polynomial. In a bouquet, when all cycles are odd and the equal-length groups are balanced, the determinant formula from the Schur complement is independent of the signed contribution because O_s=0. Averaging the characteristic polynomial over independent edge signs gives the same expression, since the determinant is linear in the central diagonal and each cycle sign has mean zero. The average equals the matching polynomial by the determinant expansion. This gives an affirmative answer in the common-center cancellation setting as well as the minimizing-sign classification.

The same cancellation gives an optimum if a tree connects several centers and each opposite-sign pair is attached at a single center. To see this, remove all noncenter vertices of the odd cycles. At λ at least the spectral radius of any competing signature, the removed path blocks are positive definite, as the lower bound from a center with a pair is at least 2. Switching can fix the signed tree edges for both A and −A. In the resulting two Schur matrices, the contribution of the odd cycles to the diagonal changes sign, and the rest of the matrices agree. Their average is the Schur matrix for the locally paired signature, which has zero signed contribution at every center. Positive semidefiniteness is preserved by averaging. Thus the paired signature's radius is at most the competing radius. The four-triangle cactus permits cycles to attach at different vertices of another signed cycle and shows that a pairing of lengths and signs alone does not ensure optimality.

## Reproduction

Run `python3 verify.py` to reproduce the nine-vertex counterexample by computing exact leading principal minors of 8I±3A for all normalized cycle-sign choices. The script also exhaustively compares the predicted bouquet minimizers with the exact rational objective on a range of finite inputs. The proof above treats all cycle lengths and all signatures.

`PathDecay.lean` formalizes the two-step path determinant growth and the exact rational inequalities of the cactus comparison.
