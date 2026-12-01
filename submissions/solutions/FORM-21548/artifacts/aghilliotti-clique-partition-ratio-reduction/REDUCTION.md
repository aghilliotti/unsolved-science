# A finite approximation to the extremal clique partition ratio

Define
\[
M_n=\max_{|V(G)|=n,\ E(G)\ne\varnothing}
       \frac{\operatorname{cp}(G)}{n^2\operatorname{cc}(G)},
\qquad c=\limsup_{n\to\infty}M_n.
\]
The number \(c\) is the supremum in the ratio problem of Erdős, Faudree and Ordman. The strict inequality in their question holds for infinitely many orders for every constant below \(c\) and for no constant above it. [ENDPOINT.md](ENDPOINT.md) proves that the strict inequality at the endpoint holds at every sufficiently large order. The exact value of the constant remains open.

The construction in [LOWER-BOUND.md](LOWER-BOUND.md) gives \(\liminf M_n\ge1/56\) by taking \(m=\lfloor n/7\rfloor\) and adding isolated vertices. The Erdős–Goodman–Pósa partition bound \(\operatorname{cp}(G)\le\lfloor n^2/4\rfloor\) implies that cover numbers of fourteen or more give at most \(1/56\). This leaves only the at most thirteen covering cliques described below. [Ratio question](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html) · [Partition bound](https://doi.org/10.4153/CJM-1966-014-3)

## Fixed-size clique partitions

Fix \(1\le t\le13\) and \(r\ge3\). The vertex types are the subsets \(S\) of \(\{1,\ldots,t\}\), including the empty set. A vertex belongs to type \(S\) if it belongs to exactly the covering cliques indexed by \(S\). Vertices of types \(S,T\) are adjacent exactly when \(S\cap T\ne\varnothing\). Conversely every graph defined by these intersection rules has a cover by at most \(t\) cliques. This is the classical intersection representation of edge clique covers. [Erdős, Goodman and Pósa](https://doi.org/10.4153/CJM-1966-014-3) · [Ning, Introduction](https://arxiv.org/html/2608.11536v1#S1)

Let \(p=(p_S)\) be any point of the simplex on the types. For every unordered adjacent type pair \(\alpha=\{S,T\}\) allow edge density \(d_\alpha=p_Sp_T\) when \(S\ne T\) and \(d_\alpha=p_S^2/2\) when \(S=T\ne\varnothing\). Here a type pair may contain two copies of the same nonempty type. A clique pattern \(a\) is a multiset of between three and \(r\) types, with any two intersecting, counting repeated types. Let \(e_{a,\alpha}\) be the number of edges of type pair \(\alpha\) in that pattern and let \(w_a=\binom{|a|}{2}-1\). The linear program
\[
P_{t,r}(p)=
\max\left\{\sum_a w_a x_a:x_a\ge0,\quad
                   \sum_a e_{a,\alpha}x_a\le d_\alpha
                   \text{ for each }\alpha\right\}
\]
records the maximum fractional clique-packing savings. Write \(C_{t,r}(p)=\sum_\alpha d_\alpha-P_{t,r}(p)\).

For any sequence of these graphs whose type proportions tend to \(p\), the minimum number of partition cliques of orders at most \(r\), divided by \(n^2\), tends to \(C_{t,r}(p)\). To see this, symmetrize fractional weights under vertex permutations within each type. This gives exactly the stated LP with the actual edge counts divided by \(n^2\) and with patterns that occur. Conversely, distribute the weight of each permitted pattern uniformly over its copies to reconstruct a packing. All patterns on positive limiting types occur for sufficiently large \(n\). Patterns using a type of limiting proportion zero have vanishing total weight, since every such clique uses an edge of vanishing density incident to such a type. The LP is continuous in its density vector. To decrease a capacity by \(\delta\), reduce the weights on patterns using that edge type until the inequality holds. The total removed weight is at most \(\delta\) because every affected pattern uses at least one such edge. Repeat for every decrease to bound the variation of \(P\) by \(\max_a w_a\) times the sum of absolute capacity changes. Finally the weighted packing theorem makes the difference between integral and fractional packing \(o(n^2)\) for fixed \(r\). Uncovered edges supply size-two cliques. [Rohatgi, Urschel and Wellens, Theorem 3.4](https://math.mit.edu/~urschel/publications/p2021d.pdf#page=11)

## An explicit uniform truncation bound

Rohatgi, Urschel and Wellens prove a qualitative uniform truncation bound using Wilson’s theorem. The affine-plane construction below gives an explicit size cutoff and error. [Rohatgi, Urschel and Wellens, Lemma 3.3](https://math.mit.edu/~urschel/publications/p2021d.pdf#page=10)

For an integer \(q\ge4\), every \(K_s\) with \(s>q\) has an edge partition into at most \(16s^2/q\) cliques of size at most \(2q\). If \(q<s<q^2\), take a prime \(p\) with \(\lceil\sqrt{s}\rceil\le p\le 2\lceil\sqrt{s}\rceil\) by Bertrand’s postulate. Embed the vertices in the affine plane over \(\mathbb F_p\). Its \(p^2+p\) lines partition the edges after intersection with the embedded vertices. Each line has at most \(2q\) vertices. Since \(\sqrt{s}\ge2\), \(p^2+p\le 11s\le16s^2/q\).

If \(s\ge q^2\), split into \(q\) groups of sizes differing by at most one. Put \(b=\lceil s/q\rceil\) and take a prime \(p\in[b,2b]\). Embed group \(i\) injectively in row \(i\) of the affine plane. Every edge between distinct rows lies in a unique nonhorizontal line, which takes at most one vertex from each row. Thus there are at most \(p^2\le (25/4)s^2/q^2\) cliques to cover all crossing edges. Each group size \(s_i\) is at least \(q\). When \(s_i=q\) it needs one clique. Otherwise use induction, giving at most \(16s_i^2/q\) cliques together. The inequality
\[
\sum_i s_i^2\le s\left\lceil s/q\right\rceil\le 5s^2/(4q)
\]
bounds the total cost by \((25/4+20)s^2/q^2\le16s^2/q\).

Apply this replacement to cliques of order \(s>2q\) in an optimal partition of any graph \(G\). The edge sets are disjoint and \(s^2\le4\binom s2\), so the count increases by at most \(64|E(G)|/q\le32n^2/q\). In particular, writing \(\operatorname{cp}_{2q}\) for the restricted optimum,
\[
0\le \operatorname{cp}_{2q}(G)-\operatorname{cp}(G)\le32n^2/q.
\]

## Optimizing the finite programs

Set
\[
U_q=\max\left\{\frac1{56},\
       \max_{1\le t\le13}\frac1t\max_p C_{t,2q}(p)\right\}.
\]
For any subsequence realizing \(\limsup M_n\) with cover number at most thirteen, take a further subsequence of fixed cover number \(t\) and convergent proportions \(p\). The restricted optimum gives \(c\le U_q\). Conversely for any \(p,t\), approximate \(p\) by type counts in graphs on \(n\) vertices. Their true cover number is at most \(t\). The truncation bound and the limit of the restricted optimum give
\(\liminf M_n\ge C_{t,2q}(p)/t-32/q\). If the positive types give no edges then \(C_{t,2q}(p)=0\), so the same bound is automatic. Also \(\liminf M_n\ge1/56\). Thus for every \(q\ge4\),
\[
U_q-\frac{32}{q}\le \liminf M_n\le \limsup M_n\le U_q.
\]
This proves that \(M_n\) has a limit and gives a finite procedure to approximate it to arbitrary certified absolute accuracy.

Indeed \(p\mapsto(d_\alpha)\) is 1-Lipschitz in the \(\ell^1\) norms, by viewing the capacities as half the sum over ordered pairs and using \(\|p\otimes p-p'\otimes p'\|_1\le2\|p-p'\|_1\). Therefore \(C_{t,2q}\) is Lipschitz with constant at most \(1+\max_a w_a\). On a simplex with \(k=2^t\) types, take all rational vectors with denominator \(N\) and check their linear programs by rational arithmetic. Any simplex point is within \(2k/N\) in \(\ell^1\) of a grid point, by rounding down all coordinates and distributing the remainder. Thus the largest grid value of \(C_{t,2q}\) bounds its maximum from below, with upper error at most \((1+\max_a w_a)2k/N\). This gives finite optimization problems for approximating the extremal constant. Its exact value remains open.
