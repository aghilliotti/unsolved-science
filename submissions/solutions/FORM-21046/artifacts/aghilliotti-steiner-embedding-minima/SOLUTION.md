# Counterexamples to the proposed embedding minimum, with exact small-extension thresholds

Sarvate and Zhang's Section 6 asks for the smallest \(s\) such that a \(\operatorname{GDD}(m,n,3;0,\lambda)\) embeds into a \(\operatorname{BIBD}(mn+s,3,\lambda)\) in the remaining case \(n\equiv5\pmod6\), \(m\ge3\) with \(m\equiv1,3\pmod6\), and \(\lambda\equiv1,5\pmod6\). They guess \(s=mn+1\) when \(m\equiv3\), and \(s=mn+3\) when \(m\equiv1\). Both guesses are false. The exact minima at \((m,n,\lambda)=(3,5,1)\) and \((7,5,7)\) are 6 and 2, respectively. We determine the minimum whenever it is at most four and give the exact minimum for every remaining parameter in the three-group case. [Sarvate–Zhang, Section 6 and Table 1](https://combinatorialpress.com/article/jcmcc/volume%20120/an-open-problem-in-embedding-2.pdf)

Throughout, block repetitions are allowed, as in the source's Example 1. Every pair from distinct old groups is already used \(\lambda\) times by the input blocks. An embedding is therefore exactly a triangle decomposition of the remaining multigraph, with \(\lambda\) copies of each pair internal to an old group and of each pair meeting the set of extra points. This reduction makes the answer independent of the initial design. Write \(s_{\min}\) for the optimum.

## Exact thresholds

Let \(r=1\) if \(\lambda\equiv1\pmod6\), and \(r=5\) if \(\lambda\equiv5\pmod6\). Then:

- Two extra points are feasible exactly when \(m\equiv1\pmod6\) and \(\lambda\ge mr\). In this case \(s_{\min}=2\).
- Four extra points are feasible exactly when \(\lambda\ge (m+1)/2\). If two are infeasible and four are feasible, \(s_{\min}=4\).
- For \(m=3\), \(s_{\min}=6\) when \(\lambda=1\), and \(s_{\min}=4\) for all other \(\lambda\equiv1,5\pmod6\).
- For \(\lambda=1\), \(m\equiv1\pmod6\), and \(m+1\le n\), the exact minimum is \(m+1\).

No positive odd \(s\) is admissible, since the total order must be odd. The case \(s=0\) would require a \(\operatorname{BIBD}(n,3,\lambda)\) within every group. It is impossible since \(\lambda\binom n2\not\equiv0\pmod3\) in this residue class.

For an old group \(G\), let \(e_G\) count triples with one point in \(G\) and two extra points. For an extra point \(u\), the number of these triples containing \(u\) is odd, because among the \(\lambda n\) edges from \(u\) to \(G\), all others use two such edges per triple. In particular \(e_G\ge s/2\). The total number of local pairs represented by the triples meeting \(G\) is
\[
 \lambda\left(\binom n2+ns\right)+e_G\equiv0\pmod 3.
\tag{1}
\]
This counts the pairs among the extra points that are used locally, with multiplicities. Across all groups, \(\sum_G e_G\le\lambda\binom{s}{2}\).

### Two extra points

The total order \(mn+2\) is admissible only if \(m\equiv1\pmod6\). With two extra points \(e_G\) is odd and (1) gives \(e_G\equiv\lambda\pmod3\), so \(e_G\ge r\) and \(\lambda\ge mr\).

Conversely, take \(r\) copies of a Steiner triple system of order \(n+2\) on each group with the shared pair of extra points. Each copy uses the shared pair once. A layer of index 6 on the same points can either consume six copies of the extra pair, by repeating the Steiner system six times, or consume none, by taking a \((3,6)\)-GDD of type \(1^n2^1\). The latter has one hole of size two, \(n\) singleton groups, and covers every other pair six times. Its existence follows from the incomplete triple system theorem stated as Theorem 1.4 in Wang and Yin. Its conditions hold because \(2\le n-1\), 6 is even, and the pair count is multiplied by 6. Add \((\lambda-r)/6\) layers in each group. Use \((\lambda-mr)/6\) layers of the first type in one group, and all other layers of the second type. Both layer counts are nonnegative integers, and their total consumes precisely \(\lambda\) uses of the extra pair. [Wang–Yin, Theorem 1.4](https://ajc.maths.uq.edu.au/pdf/46/ajc_v46_p051.pdf)

### Four extra points

Here (1) gives \(e_G\equiv0\pmod3\) and parity gives \(e_G\ge2\), so \(e_G\ge3\). Hence \(3m\le6\lambda\), or \(\lambda\ge(m+1)/2\) for odd \(m\).

For sufficiency, start with a Steiner triple system on \(n+4\) points for each group. Choose three of its points that form a block as three of the extra points and any point outside that block as the fourth. Remove the block on those three extra points. The resulting design uses every within-group and old–extra pair once. Its pairs between extra points form a three-edge star centered at the fourth point. The local index can be increased to \(\lambda\) without using more extra pairs by adding \((\lambda-1)/2\) copies of a \((3,2)\)-GDD of type \(1^n4^1\). Its conditions hold because \(4\le n-1\), 2 is even and \(\binom n2+4n\equiv0\pmod3\). [Wang–Yin, Theorem 1.4](https://ajc.maths.uq.edu.au/pdf/46/ajc_v46_p051.pdf)

Label the extra points \(0,1,2,3\). Choose integers \(c_i\ge\max(0,(m-\lambda)/2)\) summing to \(m\), which is possible since \(2\lambda\ge m\). Designate point \(i\) as the local star center for \(c_i\) groups. For each \(i\), add the all-extra triangle omitting \(i\) with multiplicity
\[
 c_i+\frac{\lambda-m}{2}.
\]
These integers are nonnegative. If \(\{i,j\}\) has complementary points \(k,\ell\), its total multiplicity after this step is \((c_i+c_j)+(c_k+c_\ell)+\lambda-m=\lambda\). Thus all the remaining pairs have the required multiplicity.

## Six extra points for three groups at index one

For \(m=3,\lambda=1\), the lower bound of six follows from the two thresholds and parity. Partition the six extra points into three disjoint pairs of centers. Give each center pair's edge to one local graph. Between any two center pairs, the four edges split into two perfect matchings. Give one matching to each of the two local graphs. This partitions the extra \(K_6\) into three five-edge trees, each formed by a center edge and two leaves attached to each center.

It is enough to decompose the graph on one old group and the six extra points that has all the old pairs, all the old–extra pairs, and the five edges of its assigned tree. For \(n=5\) and \(n=11\), the files `patch5.txt` and `patch11.txt` give local decompositions using 15 and 42 blocks, respectively. Labels \(0,\ldots,n-1\) are the old group, labels \(n,n+1\) are the centers, and leaves \(n+2,n+3\) attach to \(n\) while \(n+4,n+5\) attach to \(n+1\). The certificates were found by solving finite exact-cover instances and are checked by direct pair counting.

For \(n\ge17\) with \(n\equiv5\pmod6\), keep the five original old vertices and the six extra vertices as a single hole of size 11. Add \(n-5\) new old vertices as singleton groups. A \(3\)-GDD of type \(1^{n-5}11^1\) covers exactly the missing local pairs. By Colbourn, Hoffman and Rees's theorem, it exists because \(t=n-5\) is a positive multiple of six, \(11\le t-1\), \(t-1+11\) and \(t\) are even, and \(\binom t2+11t\equiv0\pmod3\). Its blocks leave the original local patch intact. Applying this separately in each old group covers all required pairs. [Colbourn–Hoffman–Rees](https://doi.org/10.1016/0097-3165(92)90099-G) [Conditions restated in Wang–Yin, Theorem 1.2](https://ajc.maths.uq.edu.au/pdf/46/ajc_v46_p051.pdf)

## Another exact family at index one

Suppose \(m\equiv1\pmod6\), \(\lambda=1\), and \(s=m+1\le n\). The parity condition at any extra point requires at least one edge to another extra point for each old group, so every feasible extension has \(s-1\ge m\). To attain equality, partition the extra \(K_s\) into \(s-1=m\) perfect matchings and allocate one matching to each group.

Within an old group choose one distinguished point \(x\). A Steiner triple system on the \(s+1\) points consisting of \(x\) and the extras exists since \(s+1\equiv3\pmod6\). Its triples through \(x\) give a perfect matching on the extras. Relabel so it is the allocated matching. The Doyen–Wilson theorem embeds this Steiner system in one on the whole group and the extras. Indeed \(n+s\equiv1\pmod6\), and \(n\ge s+3\) by the residues, so \(n+s\ge2(s+1)+1\). Delete the triples entirely on the extra points. Every pair with an old endpoint is preserved, and the remaining extra pairs are exactly the allocated matching. The union over groups completes the embedding. At \((m,n,\lambda)=(7,11,1)\) this gives \(s_{\min}=8\), whereas the source guesses 80. [Doyen–Wilson](https://doi.org/10.1016/0012-365X(73)90139-8)

These results give exact minima in the stated parameter ranges. The general optimum outside those ranges remains open. Run `python3 verify.py` to check six completed embeddings including the counterexamples, the local decompositions, and both choices of layer for two extra points. The incomplete triple system existence theorem used for the zero-new-edge layers is due to Stern and is reproduced by Wang and Yin. [Wang–Yin, Theorem 1.4 and reference 11](https://ajc.maths.uq.edu.au/pdf/46/ajc_v46_p051.pdf)
