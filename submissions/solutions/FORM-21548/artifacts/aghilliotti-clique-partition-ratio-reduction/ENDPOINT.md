# The strict endpoint is attained

The asymptotic constant \(c=\lim M_n\) from [REDUCTION.md](REDUCTION.md) satisfies \(M_n>c\) for all sufficiently large \(n\). Thus the strict inequality in the source question admits a largest constant. The finite linear programs approximate it to arbitrary certified accuracy. Its exact value remains open here.

For \(q\ge4\), let \(C_{t,2q}(p)\) be the normalized restricted partition function. For fixed \(t,p\), take graphs with type proportions tending to \(p\). If \(Q\ge q\), then on these graphs
\[
0\le \operatorname{cp}_{2q}(G)-\operatorname{cp}_{2Q}(G)
\le \operatorname{cp}_{2q}(G)-\operatorname{cp}(G)
\le 32 n^2/q.
\]
Passing to the limit shows that the continuous functions \(C_{t,2q}\) converge uniformly to a continuous function \(C_t\). The same truncation estimate gives \(\operatorname{cp}(G)/n^2\to C_t(p)\) along any sequence with these limiting proportions. The [four-clique construction](LOWER-BOUND.md) uses the type containing all four labels with mass 3/7 and each of the four singleton types with mass 1/7. It yields a point with \(C_4(p)/4=1/56\). The finite approximation therefore gives
\[
 c=\max_{1\le t\le13}\max_p C_t(p)/t.
\]
Fix a maximizing pair \(t,p\). Work on the support \(I=\{i:p_i>0\}\) of the chosen proportions. Empty types have no edges. Every adjacent unordered type pair \(ij\) on \(I\) has strictly positive density \(d_{ij}\).

The fractional clique partition program for cutoff \(2q\) minimizes the sum of pattern weights, with patterns of size two through \(2q\) and edge capacities enforced as equalities. Its value is \(C_{t,2q}(p)\): a fractional packing of larger cliques leaves capacities that can be filled by size-two patterns. Patterns on types outside \(I\) contribute zero. In the dual, assign a real weight \(z_{ij}\) to every adjacent type pair. The constraints require that the sum over the edges of each permitted clique pattern be at most one. The objective is \(\sum_{ij} d_{ij} z_{ij}\). Finite linear programming duality gives an optimizing vector for each cutoff.

All dual weights are at most one by the size-two constraints. Each optimizing vector has nonnegative objective because the zero vector is feasible. Consequently each coordinate \(z_{ij}\) is bounded below by \(-\sum_{ab\ne ij}d_{ab}/d_{ij}\). A subsequence of these vectors converges as the cutoff tends to infinity. Its limit \(z\) satisfies the constraint for every finite clique pattern and has objective \(C_t(p)=tc>0\).

For every nonempty type \(i\) in \(I\), the constraint for \(s\) copies of \(i\) gives \(\binom{s}{2}z_{ii}\le1\), so \(z_{ii}\le0\). The positive objective then forces some adjacent pair \(i\ne j\) to have \(z_{ij}>0\). If both \(z_{ii}=z_{jj}=0\), the constraint for \(s\) copies of each of \(i,j\) gives \(s^2 z_{ij}\le1\) for every \(s\), a contradiction. Thus
\[
 H(p):=-\frac12\sum_{i\in I}p_i z_{ii}>0,
\]
where the sum is over nonempty types.

For any proportions \(u\) supported on \(I\), write \(F(u)=\sum_{ij}d_{ij}(u)z_{ij}\). The vector \(z\) is feasible at every finite cutoff, so \(F(u)\le C_t(u)\le tc=F(p)\). The homogeneous quadratic \(F\) is maximized at \(p\), in the relative interior of the simplex on \(I\). Its derivative along every direction of coordinate sum zero vanishes there. For each \(n\), round \(np\) to integer counts of sum \(n\) on \(I\) with error less than one in each coordinate and call their normalized proportions \(p^{(n)}\). Since \(F\) is quadratic, \(F(p^{(n)})=tc+O(n^{-2})\).

Use these counts to form the graph \(G_n\) with the intersection adjacency rules. Every clique in any partition has total dual weight at most one. Exact edge counts between different types agree with the quadratic density, while the diagonal count is \(\binom{np_i^{(n)}}{2}\). Summing the dual weights over the edges gives
\[
\frac{\operatorname{cp}(G_n)}{n^2}
\ge F(p^{(n)})+\frac{H(p^{(n)})}{n}
=tc+\frac{H(p)}{n}+O(n^{-2}).
\]
Hence \(\operatorname{cp}(G_n)/n^2>tc\) for all sufficiently large \(n\). Since \(\operatorname{cc}(G_n)\le t\) and \(G_n\) has edges for these orders, \(M_n>c\).
