# A lower bound for the clique partition to clique cover ratio

The ratio question of Erdős, Faudree and Ordman, listed as Problem 102 in the UCSD concordance to Chung and Graham’s *Erdős on Graphs*, asks for the largest constant \(c\) for which some \(n\)-vertex graph \(G_n\) has \(\operatorname{cp}(G_n)/\operatorname{cc}(G_n)>cn^2\) for infinitely many \(n\). Here both parameters concern edges, with every edge in at least one member of a clique cover and in exactly one member of a clique partition. Their original construction gives \(c\ge 1/64\). The estimate below gives \(c\ge 1/56\), using the same graph family with different part sizes. The other question grouped with it in Chung’s survey concerns the difference of the parameters and was addressed separately in 2026. [Catalog book concordance](https://mathweb.ucsd.edu/~erdosproblems/erdos/) · [Problem 102](https://mathweb.ucsd.edu/~erdosproblems/All.html) · [Ratio question](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html) · [Chung, Problem 66](https://fanchung.ucsd.edu/wp/ramsey_survey.pdf#page=14) · [Erdős, Faudree and Ordman, Example 1](https://www.renyi.hu/~p_erdos/1988-04.pdf#page=4) · [Difference problem](https://arxiv.org/abs/2608.11536)

For every positive integer \(m\), take a clique \(A\) of order \(3m\) and four disjoint cliques \(B_1,B_2,B_3,B_4\) of order \(m\). Join every vertex of \(A\) to every vertex of each \(B_i\). The four cliques \(A\cup B_i\) give a cover. Fix \(a\in A\) and choose one vertex \(b_i\in B_i\) for each \(i\). Since the \(b_i\) are pairwise nonadjacent, no clique covers two of the four edges \(ab_i\). Thus \(\operatorname{cc}(G_{7m})=4\).

For any partition of the vertices into \(A\) and \(B\), let \(a,b\) be the numbers of vertices of a clique in the two parts. The Erdős–Faudree–Ordman crossing bound follows by summing
\[
ab\le 1+\binom a2+2\binom b2
\]
over the partition cliques. To see the inequality, put \(d=a-b\). Twice the right side minus twice the left side is \(d(d-1)+(b-1)(b-2)\), nonnegative because each term is the product of two consecutive integers. The sum of the \(ab\) terms counts every crossing edge once. The binomial terms count the edges within the two sides once each.

Apply the bound with \(B=B_1\cup B_2\cup B_3\cup B_4\). There are \(12m^2\) crossing edges, \(\binom{3m}{2}\) internal edges in \(A\), and \(4\binom m2\) internal edges in \(B\). Therefore
\[
\operatorname{cp}(G_{7m})\ge
12m^2-\binom{3m}{2}-8\binom m2
=\frac{7m^2+11m}{2}.
\]
Dividing by four gives
\[
\frac{\operatorname{cp}(G_{7m})}{\operatorname{cc}(G_{7m})}
\ge \frac{(7m)^2}{56}+\frac{11m}{8}
> \frac{(7m)^2}{56}.
\]

Within this four-clique construction, if the centre has size fraction \(x\) and the leaf cliques all have equal size, the leading coefficient of the crossing lower bound divided by four is
\[
\frac14\left(x(1-x)-\frac{x^2}{2}-\frac{(1-x)^2}{4}\right)
=\frac{1}{56}-\frac{7}{16}\left(x-\frac37\right)^2.
\]
This quantifies the improvement from the original centre fraction \(1/2\). The overall optimum over all graphs remains unproved here.

## Exact fractional count for the witness family

For \(m\ge7\), give total rational weights
\[
x=\frac{3m^2+15m}{2},\qquad y=\frac{3m^2+3m}{2},\qquad
z=\frac{m^2-7m}{2}
\]
to the following groups of cliques. Within each group distribute its weight uniformly over all cliques of that form, using any one leaf clique for its leaf vertices.

| Group | Central vertices | Leaf vertices | Central edges per clique | Leaf edges per clique | Crossing edges per clique |
| --- | ---: | ---: | ---: | ---: | ---: |
| \(x\) | 2 | 1 | 1 | 0 | 2 |
| \(y\) | 2 | 2 | 1 | 1 | 4 |
| \(z\) | 3 | 2 | 3 | 1 | 6 |

Each edge type is an orbit under the graph automorphisms that permute the central vertices, the leaf cliques and the vertices within each leaf clique. The weighted totals \(x+y+3z\), \(y+z\), and \(2x+4y+6z\) are exactly the central, leaf and crossing edge counts. Thus each edge has weight one, and the crossing lower bound also shows that this fractional partition is optimal. Its total weight is \(x+y+z=(7m^2+11m)/2\).

For clique orders at most five, take the packing objective that assigns a clique of order \(r\) weight \(\binom r2-1\), the number saved when its edges are grouped instead of listed separately. The weighted finite-family rounding theorem applies uniformly to all \(n\)-vertex graphs. It gives an edge-disjoint packing with objective within \(o(m^2)\) of that of the fractional partition. Add the omitted edges as two-vertex cliques. Combined with the lower bound, this gives
\[
\operatorname{cp}(G_{7m})=(7m^2+11m)/2+o(m^2),\qquad
\lim_{m\to\infty}\frac{\operatorname{cp}(G_{7m})}{\operatorname{cc}(G_{7m})(7m)^2}=\frac1{56}.
\]
[Rohatgi, Urschel and Wellens, Theorem 3.4](https://math.mit.edu/~urschel/publications/p2021d.pdf#page=11)

[CrossingBound.lean](CrossingBound.lean) checks the crossing inequality, the arithmetic lower bound, and the fractional template weights. The edge counts and symmetry argument appear above. [REDUCTION.md](REDUCTION.md) gives the finite global approximation and its error bound.
