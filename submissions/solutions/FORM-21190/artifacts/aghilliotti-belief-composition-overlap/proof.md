# An overlap criterion for agreement and properness of belief compositions

This answers Open Problems 1 and 2 in Kratochvíl and Jiroušek's 2013 paper. It gives necessary and sufficient conditions on the two input focal lists for the \(D\)- and \(F\)-compositions to agree and, separately, for the \(D\)-composition to be proper. The conditions compute all alternating sums on the overlap frame and generate a sparse list of candidate joint masses. They apply to the original 2013 rule, which allows intermediate signed assignments. [2013 source, §§1.2 and 2.2](https://isipta13.sipta.org/proceedings/papers/s015.pdf)

## Input and criterion

Write \(X,Y,Z\) for the configuration spaces corresponding to the left-only, shared, and right-only variables. Write \(m_1\) for the assignment on \(X\times Y\) and \(m_2\) for the assignment on \(Y\times Z\). A focal set has nonzero mass. For a focal set \(A\) or \(B\), let \(A_Y\) or \(B_Y\) be its projection onto \(Y\). For \(S\subseteq Y\), let \(A|_S\) and \(B|_S\) be their restrictions to shared coordinates in \(S\). For \(S\ne\varnothing\) and \(S\subseteq A_Y\cap B_Y\), write \(A|_S\bowtie B|_S\) for their natural join.

Compute the right overlap commonality from the input
\[
q(U)=\sum_{B:U\subseteq B_Y}m_2(B),\qquad
h(U)=
\begin{cases}1/q(U)&q(U)>0,\\0&q(U)\le0.\end{cases}
\]
The branch for nonpositive commonalities is the original removal rule. For \(S\subseteq T\subseteq Y\), form the overlap kernel
\[
k(S,T)=\sum_{U:S\subseteq U\subseteq T}(-1)^{|U\setminus S|}h(U).
\tag{1}
\]
For each focal pair \(A_0,B_0\), set \(T=(A_0)_Y\cap(B_0)_Y\). For every nonempty \(S\subseteq T\), add \(m_1(A_0)m_2(B_0)k(S,T)\) to the entry \(\mu(A_0|_S,B_0|_S)\), initially zero. Write \(G=\sum_{A,B}\mu(A,B)\).

For an \(A,B\) with common nonempty projection \(S=A_Y=B_Y\), the original \(F\)-rule gives the following scalar computed directly from the inputs:
\[
f(A,B)=m_1(A)\begin{cases}
m_2(B)/m_2^{\downarrow Y}(S)&m_2^{\downarrow Y}(S)>0,\\
1&m_2^{\downarrow Y}(S)=0,\ B=S\times Z,\\
0&\text{otherwise}.
\end{cases}
\tag{2}
\]
Whenever the original \(D\)-composition is defined, the two answers are as follows.

- **Open Problem 1.** The compositions agree exactly when \(\mu(A,B)=G f(A,B)\) for each such \(A,B\).
- **Open Problem 2.** For proper inputs, the \(D\)-composition is proper exactly when \(G\mu(A,B)\ge0\) for each such \(A,B\).

These conditions can be checked over the union of the accumulated support and the \(F\)-support from (2). The first condition applies with signed inputs wherever both of the 2013 formulae define assignments. All normalizations and comparisons concern nonempty sets, as in the source. If the input's Dempster combination is undefined or \(G=0\), the sequential 2013 \(D\)-procedure has no normalized output. In the usual overlap-coverage case \(q((A_0)_Y)>0\) for every focal set \(A_0\) of \(m_1\) and proper inputs, both normalization factors are positive and \(G=1\), as shown below.

The input also gives \(G\) directly through
\[
G=\sum_{A_0}m_1(A_0)\!\!\sum_{\substack{\varnothing\ne U\subseteq(A_0)_Y\\q(U)>0}}\!\!(-1)^{|U|+1}.
\]
To obtain this identity, sum the accumulation formula over all nonempty \(S\) and pair terms. At fixed \(U\), summing the right focal weights gives \(q(U)\), so \(h(U)q(U)\) is the indicator of \(q(U)>0\). The sum of \((-1)^{|U\setminus S|}\) over nonempty \(S\subseteq U\) is \((-1)^{|U|+1}\).

The number of generated \(D\)-entries before aggregation is at most the product of the two focal-list lengths times \(2^{|Y|}-1\). The overlap kernels can be shared across focal pairs with the same intersection \(T\).

## Proof

For any \(W\subseteq T\), the elementary cancellation of alternating subset sums in (1) yields
\[
\sum_{S:W\subseteq S\subseteq T}k(S,T)=h(W).
\tag{3}
\]
Indeed, after swapping the two finite sums, the coefficient of \(h(U)\) is \(\sum_{S:W\subseteq S\subseteq U}(-1)^{|U\setminus S|}\), which equals 1 for \(U=W\) and 0 otherwise.

Every nonempty join is uniquely determined by its two projections \(A,B\) when they have the same projection onto \(Y\), so regard \(\mu\) as an assignment to nonempty joint sets. Fix a nonempty query \(C\subseteq X\times Y\times Z\), with projections \(C_{XY}\), \(C_{YZ}\), and \(W=C_Y\). A term in the accumulation from \(A_0,B_0,S\) contributes to commonality at \(C\) exactly when
\[
C_{XY}\subseteq A_0,\qquad C_{YZ}\subseteq B_0,\qquad W\subseteq S.
\]
For a contributing pair of focal sets, \(W\subseteq T\), so summing over \(S\) gives \(h(W)\) by (3). Summing the focal pair weights gives
\[
Q_\mu(C)=Q_1(C_{XY})Q_2(C_{YZ})h(C_Y).
\]
The original \(D\)-rule first multiplies commonalities and then divides by the right overlap commonality wherever that denominator is positive. Its intermediate combination normalizer is a constant and cancels in the subsequent normalization. Thus \(Q_\mu\) is exactly the unnormalized commonality of the rule on every nonempty query. Inclusion-exclusion on supersets determines each nonempty mass uniquely from these commonalities. Consequently the normalized \(D\)-mass at \(A\bowtie B\) is \(\mu(A,B)/G\) and all other nonempty masses are zero. The \(F\)-rule assigns (2) to \(A\bowtie B\) and is also zero off the joins. The stated tests follow.

For proper inputs satisfying overlap coverage, take a pure left assignment on one focal set \(A_0\) with overlap \(S_0\). For each nonempty \(S\subseteq S_0\), sum its coefficients over all right projections. The raw contribution on exact left projection \(A_0|_S\) is
\[
\sum_{U:S\subseteq U\subseteq S_0}(-1)^{|U\setminus S|}h(U)q(U).
\]
Here every \(q(U)>0\). This equals 1 when \(S=S_0\) and 0 otherwise. Hence the signed left marginal is the pure left input and the raw total is 1. By linearity in \(m_1\), the same conclusion holds for any covered proper left input.

## A structural criterion uniform over the left input

For a proper \(m_2\), let \(\nu_S\) be the distribution of a right focal set restricted to \(S\), when the set is drawn with weights \(m_2\) conditional on its projection covering \(S\). This is defined whenever \(q(S)>0\). There is a simple characterization of properness for every covered proper \(m_1\):
\[
\boxed{\text{Every covered left input gives a proper output}
\quad\Longleftrightarrow\quad
(\nu_U)|_S=\nu_S \text{ for all nonempty } S\subseteq U \text{ with }q(U)>0.}
\tag{4}
\]
For necessity, choose a pure left input with overlap \(U\). If its output is proper, the proved left marginal forces every focal set of its output to have that full left projection. At that projection, (1) yields right masses \(\nu_U\). Its commonality on a query with overlap \(S\) must, however, be that supplied by \(\nu_S\) in the \(D\)-rule. As that holds for every right query restricted to \(S\) and all sampled right sets cover \(S\), commonalities determine \((\nu_U)|_S=\nu_S\). More explicitly, for a query with smaller projection \(V\subseteq S\), the same argument first compares its probability with that under \(\nu_V\); choosing the pure input at \(S\) gives the identical comparison. Thus the equality holds on all right queries on \(S\).

Conversely suppose the consistency on the right side of (4) holds. For a pure left input of overlap \(U\), choose the right part by \(\nu_U\) and join. The commonality of this proper assignment coincides with the commonality of the \(D\)-rule by the consistency on every subset of \(U\). The rule has total 1 and is linear in \(m_1\) in the covered case. It therefore sends every covered proper \(m_1\) to a proper assignment.

Under (4), agreement for every such \(m_1\) is equivalent to the equality, for every covered nonempty \(U\), between \(\nu_U\) and the right distribution used by (2). That distribution conditions on projection exactly \(U\) whenever the exact projection has positive mass and is concentrated on \(U\times Z\) otherwise. Necessity and sufficiency follow by the same pure-input construction and linearity.

## Relation to later results and exact checks

The 2015 follow-up still described the general equality conditions as open. The later tightness criterion, restated as Proposition 7 in the 2023 paper, assumes that the intermediate right conditional is a proper basic probability assignment. The original 2013 problems allow a signed intermediate conditional, even for proper inputs. [2015 follow-up, §4](https://isipta15.sipta.org/data/paper/35.pdf) · [2023 follow-up, Proposition 7 and §7](https://proceedings.mlr.press/v215/jirousek23a/jirousek23a.pdf)

For example let \(X=Y=Z=\{0,1\}\) and let \(m_2\) have equal masses on
\[
\{(0,0),(0,1)\},\quad\{(1,1)\},\quad\{(0,0),(0,1),(1,0)\}.
\]
Its intermediate right conditional has mass \(-1/2\) on \(\{(1,0)\}\). With a pure left input \(\{(0,0),(1,0)\}\), both original compositions put mass 1 on its join with \(\{(0,0),(0,1)\}\). Taking the pure left input \(\{(0,1),(1,1)\}\) gives two proper but different compositions. The \(D\)-rule assigns half the mass to each of the two possible singleton right fibers, while the \(F\)-rule uses only \(\{(1,1)\}\).

Run `python3 check.py` for exact verification of the accumulation formula against full joint-frame commonality inversion on finite test cases, including signed inputs and the displayed example. `OverlapKernel.lean` checks the alternating coefficient and the resulting recovery of the value at the bottom of the Boolean interval.
