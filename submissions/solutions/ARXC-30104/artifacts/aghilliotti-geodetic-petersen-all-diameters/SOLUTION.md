# Geodetic Petersen subdivisions at every diameter

For every integer $d\ge 2$, the number of geodetic subdivisions of a fixed labeled Petersen graph with diameter $d$ is $\binom{d+3}{5}$. More precisely, let $M_1,\ldots,M_6$ be its six perfect matchings. Every geodetic subdivision is uniquely specified by six nonnegative integers $x_i$, with segment lengths

$$
l_e=1+\sum_{i:e\in M_i}x_i.
$$

Its diameter is $2+\sum_i x_i$. This answers Frasser’s §3.B.1 and establishes the Petersen-specific necessity conjecture in §3.A, also posed as part of Frasser–Vostrov’s Remark 3. Their Remark 4 proposes a separate unlabeled count. That count fails at diameter eight: there are exactly 12 types, while the proposed partition count is 11. [Frasser (2022), §3.B.1](https://arxiv.org/abs/2202.10663v1) · [Frasser–Vostrov (2020), Corollary 3 and Remarks 3–4](https://www.mililink.com/upload/article/107744499ijgta_v3i1_13-44.pdf).

Frasser’s §3.B.1 calls this the general number and cites [6], where the positive integer vectors assigned to fixed edge variables are explicitly counted before quotienting by isomorphism. We follow that distinction.

The proof uses a finite enumeration of trees of the ten-vertex core and exact rational elimination. Both run in `python3 verify.py` using only the standard library. The enumeration puts no upper bound on positive integer segment lengths.

## 1. Branch trees and parity

Call the ten degree-three vertices branch vertices. The fifteen degree-two paths between them are segments. Write $D(a,b)$ for the distance between branch vertices $a,b$ in the subdivision. For each branch root $r$, uniqueness of shortest paths gives a spanning tree $T_r$ of the core, with the property that its $r$–$v$ path has length $D(r,v)$ for every branch vertex $v$. Indeed, the last core edge of the unique shortest path to each vertex other than $r$ gives a parent with strictly smaller distance.

For an edge $e=ab$, if $e\in T_r$ then $|D(r,a)-D(r,b)|=l_e$. Conversely, equality means that a shortest path to one endpoint extends via $e$ to a shortest path to the other, so $e\in T_r$. If $e\notin T_r$, the two endpoint routes from $r$ balance at the real offset

$$
t=\tfrac12(l_e+D(r,b)-D(r,a))
$$

from $a$ along the segment. The strict distance difference puts this offset strictly inside the segment. When it is integral, the two routes give distinct shortest paths to that vertex, contradicting geodeticity. In particular, modulo two the edge-length vector satisfies

$$
l_e \equiv \mathbf 1_{e\notin T_r}+D(r,a)+D(r,b).
$$

Thus the vectors of cotree indicators $E\setminus T_r$ for all ten roots lie in a single coset modulo cuts. The same coset contains the segment length parity vector. Reversal of a unique shortest path also requires the $a$–$b$ tree paths in $T_a$ and $T_b$ to coincide.

## 2. An equality forced by two segments

Take distinct edges $e=ab$ and $f=cd$. They may share an endpoint. Assume $e\notin T_c,T_d$ and $f\notin T_a,T_b$. Write $t,u$ for offsets from $a,c$ along their respective segments. The distance is the minimum of the four endpoint-route lengths

$$
t+u+D(a,c),\quad
t+l_f-u+D(a,d),\quad
l_e-t+u+D(b,c),\quad
l_e-t+l_f-u+D(b,d).
$$

Indeed each expression is the length of a walk, and any path between points on distinct segments goes through endpoints of the two segments or starts or ends at one. This also works at offsets zero or the full segment length.

The first and fourth lengths sum to $L_1=l_e+l_f+D(a,c)+D(b,d)$ and the middle two sum to $L_2=l_e+l_f+D(a,d)+D(b,c)$. Both are even by §1. For example, the two congruences for $e$ at root $c$ and for $f$ at root $b$ give $D(a,c)+D(b,c)\equiv l_e+1$ and $D(b,c)+D(b,d)\equiv l_f+1$, so $L_1$ is even. Use roots $d,b$ for $L_2$. Geodeticity then forces $L_1=L_2$. To see this, simultaneously balance the two opposite pairs by taking

$$
t+u=\tfrac12(l_e+l_f+D(b,d)-D(a,c)),\qquad
t-u=\tfrac12(l_e-l_f+D(b,c)-D(a,d)).
$$

Both right-hand sides are integers, so the two offsets are either both integers or both half-integers. The strict difference inequalities $|D(a,z)-D(b,z)|<l_e$ for $z=c,d$ ensure $1/2\le t\le l_e-1/2$. Symmetrically $1/2\le u\le l_f-1/2$. If $L_1<L_2$, then $L_2-L_1\ge 2$. For half-integers, round one offset up and the other down to preserve $t+u$. This preserves the first and fourth lengths at $L_1/2$ and changes each of the other two lengths by at most one. For $L_2<L_1$, round both in the same direction to preserve $t-u$. Integer offsets already need no rounding.

Either inequality would give two minimizing routes that are distinct. An interior starting vertex sends the routes in opposite directions. If rounding puts the starting point at an endpoint of $e$, the route that starts there follows a branch path avoiding $e$, since $e$ is in neither of the trees rooted at the two endpoints of $f$. If the branch path has length zero, that route either follows $f$ or is the entire zero-length path, and the latter cannot tie with a positive-length route. The other route traverses $e$. Every minimizing walk is a shortest path because all edge lengths are positive. Consequently the lengths satisfy

$$
D(a,c)+D(b,d)=D(a,d)+D(b,c).
$$

This is a linear equation in the fifteen segment lengths for a fixed assignment of the ten trees. The verifier also checks the parity calculation using the representative of the class: $L_1$ and $L_2$ count lengths of closed core walks, so changing the parity representative by a cut does not affect either test.

## 3. Exact elimination of the tree assignments

In the verifier the core vertices are the two-element subsets of $\{0,1,2,3,4\}$, with disjointness defining adjacency. The program enumerates **every** nine-edge subset, retains the connected ones, and partitions the resulting 2,000 trees by the minimum bit mask among their cotree vector plus all 512 cuts. There are 63 represented classes. For each class the program recursively assigns a tree for every root from that entire class. It rejects a partial assignment if either a reversed path disagrees or a required equality from §2 whose endpoints have all been assigned has a nonzero row of one sign. Such an equation cannot hold at positive lengths.

At each complete assignment, the program collects every equation from §2 and performs rational row reduction. A row with just one nonzero coordinate forces the corresponding segment to have length zero. The output is

| Noncanonical branch pairs | Equation rank | Forced zero lengths | Assignments |
| ---: | ---: | ---: | ---: |
| 0 | 9 | 0 | 1 |
| 5 | 14 | 5 | 12 |
| 10 | 10 | 5 | 6 |

All 19 have the same coset as the all-odd parity vector. Every assignment remains accounted for: the two pruning rules are necessary conditions, and the 18 complete noncanonical assignments force zero lengths. Thus every geodetic subdivision has canonical branch geodesics, meaning the unique one- or two-edge shortest paths of the unweighted Petersen core. The equation space of the unique remaining assignment has dimension nine in 15 coordinates, so its solution space has dimension six.

## 4. Recovering the six coefficients

Each perfect matching is the cut between the two five-cycles left by its deletion. Every core edge belongs to exactly two matchings. The six matching incidence vectors are linearly independent, as checked by exact row reduction. Each hexagon crosses each matching exactly twice. It crosses an even number, it cannot stay in one of the pentagons, and four matching edges would use at least eight vertices.

For the canonical tree assignment, the only nonzero equations from §2 are differences of two hexagon incidence vectors. This can also be seen by inspecting all edge pairs in the checker: when both edges are off both opposite-root trees, the pair consists of distinct disjoint edges and all cross-endpoint paths have two edges, forming two simple hexagons. Each matching vector therefore solves every canonical equation. With rank nine, these six independent vectors span the solution space, so $l_e=\sum_{i:e\in M_i}y_i$ for unique real $y_i$.

Each pentagon has odd weighted length. Root at a branch vertex of the pentagon and take the opposite segment. The endpoint distances each follow the canonical two-edge paths around the pentagon, the opposite segment is off the tree, and the balancing offset is nonintegral by §1. For each matching coordinate $i$, there is a pentagon whose complementary two- and three-edge paths differ, in matching crossing counts, by two on $M_i$ and zero on the other five matchings. The verifier finds one such occurrence for each $i$. The two-edge path is strictly shorter and the perimeter is odd, so their length difference $2y_i$ is positive and odd. Therefore $x_i=y_i-1/2$ is a nonnegative integer. Every edge lies in two matchings, giving the asserted $l_e$.

## 5. Sufficiency and the diameter

Fix nonnegative integer $x_i$ and put $m=\sum_i x_i$. A canonical core path is uniquely shortest between its branch endpoints for these lengths. It uses each matching at most once because it uses at most two incident edges. Thus it crosses each cut the minimum possible number of times, exactly once when the endpoints are on different sides. Any competing path has more core edges and crosses each cut at least as many times.

A pentagon crosses any matching at most twice, so its weighted perimeter is at most $5+2m$. The verifier checks that 90 of the 105 distinct edge pairs are on a common pentagon, and that each edge occurs in a pentagon. This gives distance at most $m+2$ for all pairs on such segments. The remaining 15 edge pairs are disjoint. For each, the two opposite endpoint-route pairs of §2 form simple hexagons. Both have length $2m+6$, so the distance is at most $m+3$.

For any such pair, a distance of $m+3$ requires all four endpoint-route lengths to equal $m+3$, hence requires precisely the balancing offsets

$$
t=\tfrac12(2m+6-D(a,c)-l_f-D(a,d)),\qquad
u=\tfrac12(l_f+D(a,d)-D(a,c)).
$$

The constant term of each offset, before adding the matching weights, is $1/2$. For a cut $M_i$, let $\epsilon_{vw}$ indicate its separation of endpoints $v,w$. In $t$, the coefficient of $x_i$ is $1-(\epsilon_{ac}+\epsilon_{cd}+\epsilon_{ad})/2$, which is zero or one. It is one only if $a,c,d$ are on the same side. Then $b$ is on the other side, since otherwise the whole first hexagon crosses this matching zero times. In $u$ the coefficient is $(\epsilon_{cd}+\epsilon_{ad}-\epsilon_{ac})/2$. It is zero or one and can be one only if $f$ crosses the cut. Consequently the two offsets are half-integers and lie in $[1/2,l_e-1/2]$ and $[1/2,l_f-1/2]$. This excludes distance $m+3$ on integer vertices. Rounding both offsets to integers gives all four route lengths at least $m+2$, and the existence of at least one such pair proves diameter exactly $m+2$. This includes $m=0$.

Finally, every simple cycle of the subdivision contracts to a core cycle and its length has the parity of its core cycle, since each matching is a cut. An even core cycle has at least six edges and crosses each matching at least twice because the complement of the matching is two disjoint pentagons. Every even cycle therefore has length at least $6+2m$. If two distinct shortest paths joined the same pair of vertices, follow them between a divergence and a subsequent first reunion. The corresponding internally disjoint subpaths each have the same length at most the diameter, producing an even cycle of length at most $2m+4$. This is impossible, proving geodeticity.

## 6. Labeled and unlabeled counts

The parameter vectors of sum $d-2$ are weak compositions into six coordinates, giving $\binom{d+3}{5}$ labeled subdivisions for $d\ge 2$. Here fixed labels refer to the branch core. Below diameter two there are none.

To pass to unlabeled graphs, suppress the degree-two vertices. Every isomorphism of subdivisions induces an automorphism of the Petersen core and preserves segment lengths, and every such length-preserving core automorphism extends. The automorphism group is $S_5$ on the two-element subsets. Indeed, the five independent sets of size four are the five stars of two-element subsets through a ground element. A pairwise-intersecting family of two-element subsets without a common element is at most a triangle of size three. Thus an automorphism permutes the stars, and each vertex is determined by the two stars containing it.

The verifier counts the cycle types of the induced action on the six matchings. A parameter vector fixed by a permutation is constant on each of its cycles. Burnside’s lemma gives the following generating function in $z$, where the coefficient of $z^{d-2}$ is the number of unlabeled subdivisions:

$$
\frac1{120}\left(
\frac1{(1-z)^6}
+\frac{10}{(1-z^2)^3}
+\frac{15}{(1-z)^2(1-z^2)^2}
+\frac{20}{(1-z^3)^2}
+\frac{20}{1-z^6}
+\frac{30}{(1-z)^2(1-z^4)}
+\frac{24}{(1-z)(1-z^5)}
\right).
$$

At $d=8$ this is 12, compared with the 11 partitions of 12 into six positive parts. Plesník’s widespread Petersen graph already gives the one-coordinate family. Frasser–Vostrov established sufficient conditions and conjectured necessity. Stober and Weiß’s 2026 census enumerates all biconnected geodetic graphs through order 25, including Petersen subdivisions, and their Theorem 8 gives a general sufficient subdivision construction. The completeness result here eliminates arbitrary positive integer lengths outside the six-coordinate family and yields the exact orbit count. [Plesník (1977), §1](https://dml.cz/bitstream/handle/10338.dmlcz/136134/MathSlov_27-1977-1_9.pdf) · [Stober–Weiß (2026), §3.1, Table 2 and §6](https://doi.org/10.37236/13950) · [Upstream #1333](https://github.com/Okidoki9903/unsolved-science/pull/1333) previously audited the distinction between the two counting statements.
