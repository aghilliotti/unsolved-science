# Hard and stochastic pairwise clustering

Let \(P\) be a real symmetric positive semidefinite matrix with nonnegative entries summing to 1, and let \(W\) be an \(N\times M\) row-stochastic matrix. Write \(I(W^{T}PW)\) for the mutual information of the joint law with matrix \(W^{T}PW\). There is a row-stochastic matrix \(V\) with exactly one 1 in each row such that
\[
I(V^{T}PV)\ge I(W^{T}PW).
\]
This answers the open question in Geiger and Amjad’s §VI-D affirmatively. Their model takes \(P\) proportional to \(AA^T\) for a matrix \(A\) with positive entries, which meets the hypotheses. This result uses the same channel on both observations as required in equation (20). It also settles the Euclidean Boltzmann case in §VI-C. A separate finite metric example below shows that the conclusion can fail for arbitrary metrics. [Geiger and Amjad, §VI-D, pp. 5–6](https://arxiv.org/pdf/1608.04872#page=5)

## Convexity of a binary split

Let \(f,g\) be real Euclidean vectors. Consider any interval on which the vectors vary affinely in opposite directions \(f'=h\), \(g'=-h\), with constant \(h\). Assume that all entries of the Gram matrix
\[
G=\begin{pmatrix}u&v\\v&w\end{pmatrix},
\qquad u=\langle f,f\rangle,\quad v=\langle f,g\rangle,\quad w=\langle g,g\rangle
\]
are positive in the interval's interior. The sum of its entries \(B=\|f+g\|^2>0\) is constant. The mutual information \(J\) of the binary joint law \(G/B\) is convex on this interval.

To prove this, let \(\alpha=\langle f,h\rangle\), \(\beta=\langle g,h\rangle\), and \(\gamma=\|h\|^2\). Then \(u'=2\alpha\), \(v'=\beta-\alpha\), \(w'=-2\beta\), and \((u'',v'',w'')=(2\gamma,-2\gamma,2\gamma)\). With natural logarithms,
\[
BJ=u\log u+2v\log v+w\log w
-2(u+v)\log(u+v)-2(w+v)\log(w+v)+B\log B.
\]
Differentiating twice gives
\[
\frac{B}{2}J''=
\gamma\log\frac{uw}{v^2}
+\frac{2\alpha^2}{u}+\frac{2\beta^2}{w}
+\frac{(\alpha-\beta)^2}{v}
-(\alpha+\beta)^2\left(\frac1{u+v}+\frac1{w+v}\right).
\tag{1}
\]
If \(uw=v^2\), the two coordinates of the binary law are independent, so \(J=0\) is a local minimum of the twice-differentiable function and \(J''\ge0\).

Suppose now that \(uw>v^2\). The squared norm of the projection of \(h\) onto the span of \(f,g\) is the quadratic form of \(G^{-1}\) at \((\alpha,\beta)\), so
\[
\gamma\ge \frac{w\alpha^2-2v\alpha\beta+u\beta^2}{uw-v^2}.
\]
Put \(a=u/v\), \(b=w/v\), \(p=ab\), \(z=a+b\), \(c=1/(a+1)+1/(b+1)=(z+2)/(p+z+1)\), and \(\eta=\log p/(p-1)\). Substituting the projection bound into (1) and multiplying by \(v\) bounds \(BvJ''/2\) below by the quadratic form in \((\alpha,\beta)\) with matrix
\[
M(\eta)=
\begin{pmatrix}
1-c+(2+p\eta)/a & -(1+c+\eta)\\
-(1+c+\eta) & 1-c+(2+p\eta)/b
\end{pmatrix}.
\tag{2}
\]
For \(p\ge1\), \(\log p\ge 2(p-1)/(p+1)\). The two sides are equal at 1, and the derivative of their difference is \((p-1)^2/[p(p+1)^2]\ge0\). Thus \(\eta\ge\eta_0=2/(p+1)\). The difference \(M(\eta)-M(\eta_0)\) is a nonnegative multiple of \(\begin{pmatrix}b&-1\\-1&a\end{pmatrix}\), which is positive semidefinite because \(a,b>0\) and \(ab\ge1\).

The diagonal entries of \(M(\eta_0)\) are positive because \(1-c=(p-1)/(p+z+1)\ge0\). Direct expansion yields
\[
\det M(\eta_0)=
\frac{2(p-1)^2(2p+z+2)}{p(p+1)^2(p+z+1)}\ge0.
\tag{3}
\]
This proves that (2) is positive semidefinite. Equation (1) now gives \(J''\ge0\) in the interval's interior. The convention \(0\log0=0\) makes \(J\) continuous and extends convexity to endpoints where some entries vanish.

## Rounding a common channel

First suppose \(P\) has strictly positive entries. Fix a row of \(W\) and two output classes \(a,b\) to which that row assigns positive mass. Transfer an amount \(t\) from its mass at \(b\) to its mass at \(a\). Take the full closed interval of allowed \(t\); at either endpoint one of these two entries is zero. Other entries are fixed. On the two outputs \(Y_1,Y_2\) obtained by the common channel, merge classes \(a,b\) into a single class \(C\), yielding \(\bar Y_1,\bar Y_2\). The merged channel is fixed throughout the transfer.

By the chain rule,
\[
\begin{aligned}
I(Y_1;Y_2)
={}& I(\bar Y_1;\bar Y_2) + I(Y_1;\bar Y_2\mid\bar Y_1)\\
 &+ I(\bar Y_1;Y_2\mid\bar Y_2) + I(Y_1;Y_2\mid\bar Y_1,\bar Y_2).
\end{aligned}
\]
The first term is constant. The second term is convex because, for each event \(\bar Y_1=\bar y_1\) of positive fixed probability, the joint conditional law of \((Y_1,\bar Y_2)\) is affine in \(t\) and the conditional marginal of \(\bar Y_2\) is fixed. The product of the two conditional marginals is therefore also affine, and joint convexity of relative entropy applies. The same argument with indices exchanged proves convexity of the third term.

For the last term, if either merged label differs from \(C\), its unmerged output is fixed by that label and the conditional mutual information is zero. The event \(\bar Y_1=\bar Y_2=C\) has constant probability \(B>0\). If \(w_a(t),w_b(t)\) denote the two columns of \(W\), its unnormalized binary joint law is the Gram matrix for \(f=P^{1/2}w_a(t)\) and \(g=P^{1/2}w_b(t)\). The sum \(f+g\) is constant and the columns vary affinely. Because \(P\) is entrywise positive and the two columns are nonzero in the interior, its binary joint matrix has positive entries there. The binary result proves convexity of this fourth term, which is \(BJ\).

The total mutual information is now convex along the transfer. The larger endpoint value is at least the current value. Choose that endpoint to lower the number of positive entries in the row while keeping its sum equal to 1. Repeating finitely many transfers leaves one positive entry in each row. This proves the theorem for strictly positive \(P\), including channels with some unused output labels. The case \(M=1\) has zero mutual information.

For nonnegative \(P\), add \(\varepsilon\) to every matrix entry and divide by \(1+N^2\varepsilon\). The resulting matrix is positive semidefinite, strictly positive entrywise, and normalized. For fixed \(W\) the theorem yields a deterministic \(V\) along a subsequence \(\varepsilon\downarrow0\) with the same \(V\), since only finitely many deterministic channels exist. Continuity of mutual information on finite joint laws gives the inequality at \(P\).

## Euclidean and general metric Boltzmann models

For the Euclidean data in Example 1, the §VI-C matrix proportional to \(\exp(-\sigma\|x_i-x_j\|_2)\) is positive semidefinite for all \(\sigma>0\). This is the Laplace kernel case of Schoenberg's positive definite functions on Hilbert space. Thus the preceding theorem proves optimality of a common hard channel for every Euclidean data set and every output cardinality in §VI-C. [Geiger and Amjad, Example 1 and §VI-C](https://arxiv.org/html/1608.04872) · [Schoenberg (1938)](https://doi.org/10.1090/S0002-9947-1938-1501980-0)

The same conclusion can fail for arbitrary metrics. Take two disjoint eight-point sets \(A,B\) and a special point \(o\). Distances between distinct points within one part are 2. Distances across the parts are 1. Distances from \(o\) to either part are 3. These distances satisfy the triangle inequality. For triples in the two parts, the longest possible side is 2 and all sides on distinct points are at least 1. For a triple containing \(o\), the two sides incident to \(o\) both equal 3.

Set \(\exp(-\sigma)=3/5\) and let \(P\) have entries proportional to \((3/5)^{d(i,j)}\). Keep two output labels. Use the common channel that maps \(A\) to the first label, \(B\) to the second, and maps \(o\) to each with probability \(1/2\). Its output distribution is
\[
\frac{1}{70516}\begin{pmatrix}15069&20189\\20189&15069\end{pmatrix}.
\]
For a deterministic channel, the law is invariant under permutations of points inside each part. Its mutual information is therefore determined by how many points in \(A\) and \(B\) get the first label and by the label of \(o\). There are \(9\cdot9\cdot2=162\) cases, including the two constant channels.

The accompanying checker computes a rigorous interval for each mutual information using rational arithmetic. For \(1\le x\le2\) set \(r=(x-1)/(x+1)\). The first sixteen terms of
\[
\log x=2\sum_{k=0}^\infty\frac{r^{2k+1}}{2k+1}
\]
give a lower bound and the omitted tail is at most \(2r^{33}/(33(1-r^2))\). For other positive probabilities, multiplication by powers of 2 brings the argument into \([1,2]\), and the same series bounds \(\log 2\). Computing four joint entropy terms and two marginal entropy terms this way gives an upper bound below \(0.00974\) nats for each deterministic channel, while the exhibited stochastic channel has a lower bound above \(0.01058\) nats. This disproves hard optimality for general metric data even with two output labels. The metric is outside the Euclidean case, as its kernel has a negative eigenvalue on the vector taking values \(1,-1,0\) on \(A,B,\{o\}\), respectively.

## Verification

`BinaryHessian.lean` kernel-checks the logarithm lower bound, determinant identity, and nonnegativity of the normalized right-hand side of (1) under the projection bound in Lean 4.36. The manuscript proves the entropy chain rule reduction, the projection estimate, endpoint rounding, and extension by continuity. Run `python3 verify_metric.py` for the independent finite certificate of the 17-point example.
