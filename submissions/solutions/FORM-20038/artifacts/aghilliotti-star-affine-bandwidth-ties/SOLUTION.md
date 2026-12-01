# Equal-bandwidth tie-breaking in one-round StarAffine scheduling

Beaumont, Casanova, Legrand, Robert and Yang ask how to break ties in the optimal large-load activation order when workers have the same bandwidth. Their Proposition 4 ensures that all workers are used and that the inverse bandwidths \(g_i\) appear in nondecreasing order. Their affine model charges \(G_i+g_i x\) to send a positive chunk of size \(x\) and \(W_i+w_i x\) to compute it after reception. The master sends one chunk at a time and only distributes work. We use \(g_i,w_i>0\) and \(G_i,W_i\ge 0\). [Source, §III-C, pp. 213–214](https://www.labri.fr/perso/obeaumon/publis/tpds2005.pdf#page=7)

**Theorem.** For every such star, at all sufficiently large workloads, the optimal orders are exactly those sorting workers by increasing \(g_i\), then decreasing
\[
\theta_i=W_i-\frac{w_iG_i}{g_i}.
\]
Permutations within an equal-\((g_i,\theta_i)\) class give the same makespan. Each order gives the unique simultaneous-finish chunk allocation. The proof also supplies an explicit sufficient load cutoff.

## Capacity of a sorted order

Let \(T\) be a deadline, and let \(R\) be the time left from the start of a transfer to the deadline. At worker \(i\) the largest possible chunk is \(c_i(R-d_i)\), where
\[
c_i=\frac1{g_i+w_i},\qquad d_i=G_i+W_i.
\]
Serving this chunk leaves the following time for later transfers.
\[
f_i(R)=R-G_i-g_ic_i(R-d_i)=a_i R+b_i,
\qquad a_i=w_i c_i,\quad b_i=g_i c_iW_i-a_iG_i.
\]
In particular \(0<a_i<1\) and \(b_i\ge -G_i\). For any worker prefix and any order, the saturated transfers leave at least \(\rho T-\sum_iG_i\), where \(\rho=\prod_i a_i>0\). Thus \(T>(\sum_iG_i+\max_i d_i)/\rho\) makes every saturated chunk positive in every order.

For a suffix \(J=(i_1,\ldots,i_k)\), its saturated total load is affine in its incoming time \(R\), with slope
\[
F_J=\sum_{h=1}^k c_{i_h}\prod_{q<h}a_{i_q}.
\]
If each inverse bandwidth in \(J\) is at least \(g>0\), then
\[
g F_J\le \sum_h g_{i_h}c_{i_h}\prod_{q<h}a_{i_q}
=1-\prod_h a_{i_h}<1.
\]
This also holds for the empty suffix, which has slope zero.

In a fixed order of nondecreasing \(g_i\), every saturated transfer uniquely maximizes the total deadline load, as long as all saturated chunks are positive. To see this, use backward induction along the order. Giving worker \(i\) an amount \(x\) leaves \(R-G_i-g_i x\) for the suffix. Feasible \(x\) are at most the saturated amount, so the suffix has at least as much time as on the saturated trajectory and its saturated chunks remain positive. Its optimal capacity is the affine function already established by induction. The total objective has slope \(1-g_iF_J>0\) in \(x\). Hence \(x=c_i(R-d_i)\) is uniquely best. Idle time between transfers can be deleted because no worker has a release time.

## Comparison of two equal-bandwidth workers

Let \(i,j\) be adjacent with \(g_i=g_j=g\). Since \(b_\ell=(1-a_\ell)\theta_\ell\), the two remaining times satisfy
\[
f_j(f_i(R))-f_i(f_j(R))
=(1-a_i)(1-a_j)(\theta_j-\theta_i).
\]
Let \(J\) be the suffix after the two workers. In either order the work of the pair equals \((R-R'-G_i-G_j)/g\), where \(R'\) is the remaining time after both transfers. The suffix contributes an affine load of slope \(F_J\) in \(R'\). Thus the total load after the unchanged prefix is strictly decreasing in \(R'\) since \(F_J<1/g\). Placing \(i\) first is strictly better if \(\theta_i>\theta_j\), and both orders give the same value if \(\theta_i=\theta_j\). Adjacent interchanges establish the complete ordering criterion.

## Explicit range of optimality

Here is a direct bound ensuring that the preceding local comparison suffices for global optimality. Write \(F\) for \(F_J\) in a full order of nondecreasing \(g_i\), with all latencies ignored. Equal-\(g_i\) swaps leave this value unchanged. For arbitrary zero-latency orders, adjacent inversion removal increases the saturated slope by
\[
\left(\prod_{\ell\ {\rm before}\ i,j}a_\ell\right)c_i c_j(g_j-g_i)
\]
when \(g_i<g_j\) and the old order placed \(j\) first. This comes from subtracting the two pair slopes \(c_i+a_ic_j\) and \(c_j+a_jc_i\). The two outgoing slopes both equal \(a_ia_j\), so contributions from later workers cancel. Also, appending a missing worker to any order increases the saturated slope by its \(c_i\) times the prefix product. Consequently any order that uses a proper subset or contains a strict inverse-bandwidth inversion has saturated slope at most \(F-\delta\), where
\[
\delta=\rho\min\!\left(\min_i c_i,\
                    c_{\min}^2 \Delta_g\right)>0
\]
where \(c_{\min}=\min_i c_i\), and \(\Delta_g\) is the smallest positive gap between consecutive distinct \(g_i\) in sorted order. Omit the second term when all \(g_i\) agree. Each inversion exchanges a pair with gap at least \(\Delta_g\).

This bound applies to arbitrary chunk allocations with the same defective order, even though it was proved by comparing saturated slopes. Once latencies are ignored, an optimal deadline schedule for any fixed order exists that skips or saturates each worker. Indeed a suffix has capacity \(v R\) for some finite \(v\), by induction. A chunk on worker \(i\) can range over \([0,c_iR]\) and gives total \(x+v(R-g_ix)\). The maximum of this affine function lies at an endpoint, producing a saturated subsequence. The subsequence is still defective if it uses every worker, since its order then has the original inversion. Otherwise it is a proper subset. Its slope is at most \(F-\delta\). Adding nonnegative latencies to the original problem can only decrease achievable load.

Let \(L=\sum_i(G_i+W_i)\) and put
\[
T_0=\max\left\{L,\ \frac{\sum_iG_i+\max_i d_i}{\rho},\ \frac{F L}{\delta}\right\}.
\]
For \(T>T_0\), any full order of nondecreasing \(g_i\) can carry at least \(F(T-L)\). Take its saturated zero-latency schedule for time \(T-L\), then insert the communication latencies into the master timeline and the computation latencies into the respective processing timelines. Each completion shifts by at most \(L\), so the resulting affine schedule is feasible. The capacity \(F(T-L)\) strictly exceeds \((F-\delta)T\). Every optimum therefore uses all workers and has no strict \(g_i\) inversion. All its saturated chunks are positive, so the equal-\(g_i\) comparison above gives exactly the optimal orders.

For load \(Q>F T_0\), any feasible makespan exceeds \(T_0\), since no deadline \(T\) can carry more than \(FT\) even with all latencies removed. For the lexicographically sorted order the deadline capacity is \(FT+H\) for a constant \(H\) obtained by one pass through the affine transfers. The zero-latency upper bound gives \(H\le 0\), so \((Q-H)/F>T_0\). At this deadline the sorted order carries exactly \(Q\) and no smaller deadline can, giving the exact minimum makespan. The same pass gives the chunks. This yields \(O(p\log p)\) comparisons and \(O(p)\) additional arithmetic operations including the cutoff computation.

## Exact two-worker example

Take \(g_i=w_i=1\) for both workers and \((G_i,W_i)=(1,3),(2,1)\). The scores are \(2\) and \(-1\). The preferred order carries 12 units at deadline 20, with chunks 8 and 4. The opposite order carries \(45/4\) units at the same deadline and needs deadline 21 to carry 12 units. A single worker needs at least 27 units of time. Hence equal bandwidth alone does not make the workers interchangeable.

The difference can also persist under arbitrarily large communication speeds relative to computation. Take \(g_1=g_2=1\), \(w_1=w_2=M>0\), \(W_1=W_2=1\), \(G_1=1\) and \(G_2=2\). Then \(\theta_1-\theta_2=M\). The two orders have common capacity slope \((2M+1)/(M+1)^2\), and serving worker 1 first increases capacity by \(M/(M+1)^2\) at every sufficiently large deadline. It decreases makespan by \(M/(2M+1)\) at every sufficiently large load. Choosing \(M\) large also meets the fast-communication assumption in Wang, Wang and Meng's extension. Both orders are sorted by bandwidth alone. Consequently exact sufficiency in their Theorem 3.3 requires a tie rule. The ratio of their makespans still tends to one, which explains why an asymptotic ratio bound does not detect the difference. [Wang, Wang and Meng, §III, Theorem 3.3](https://www.jsoftware.us/vol9/jsw0907-10.pdf#page=3)
