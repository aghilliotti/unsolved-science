# The sharp Chatterjea fixed point theorem for generalized Branciari spaces

Problem 1 of Kostić's Section 4 asks for a Chatterjea fixed point theorem on generalized Branciari metric spaces and the sharp range of its constant. The entire interval \(0\le\lambda<1/2\) works. At \(\lambda=1/2\) the fixed point conclusion already fails on the integers with their usual distance. [Kostić, Definition 2.1 and Section 4, Problem 1](https://doi.org/10.29020/nybg.ejpam.v18i4.7116)

**Theorem.** Let \((X,d)\) be a nonempty complete generalized Branciari metric space. Suppose \(T:X\to X\) satisfies
\[
d(Tx,Ty)\le\lambda\bigl(d(x,Ty)+d(y,Tx)\bigr)\qquad(x,y\in X),
\qquad 0\le\lambda<\tfrac12.
\tag{1}
\]
Then it has a unique fixed point and every iteration \(x_{n+1}=Tx_n\) converges to that point. The same statement holds for each \(\nu\)-generalized Branciari space defined in Problem 5. This extends the ordinary Chatterjea theorem, which Kostić cites as reference [11].

In a generalized Branciari metric space, \(d\) is symmetric, nonnegative, separates points, and for distinct \(u,v\) outside \(\{x,y\}\),
\[
d(x,y)\le d(x,u)+d(x,v)+d(u,v)+d(u,y)+d(v,y).
\tag{2}
\]
The \(\nu\)-version bounds \(d(x,y)\) by the sum of all other unordered pair distances in the family containing \(x,y\) and \(\nu\) distinct reference points. This is the stated polygonal inequality after canceling the copy of \(d(x,y)\) on its right-hand side. Below take \(\nu=2\) for (2).

Limboo and Manandhar obtain related results for rectangular b-metrics, whose inequality bounds a distance by a constant times the sum along the three-edge path. The class in (2) contains spaces with no such finite constant. To see this, take disjoint four-point blocks. In block \(n\) give the successive edges of a four-vertex path lengths \(1/(n+1)\), and give all other pairs, including pairs across blocks, distance 1. A quadruple in one block has three edges of length 1. A quadruple meeting several blocks has at least three cross-block edges of length 1. In either case (2) holds. The ratio of an end-to-end distance to the sum along the designated path goes to infinity. The space is complete because every Cauchy sequence eventually stays in one finite block. [Limboo–Manandhar, *Chatterjea fixed point theorem in rectangular b-metric space*](https://doi.org/10.70530/kuset.v20i1.716)

## Bounding the orbit

Put \(q=2\lambda<1\). If an orbit repeats a point, its repeated tail is periodic. On the points of a periodic cycle, \(T\) is surjective. Taking preimages of a pair attaining the finite cycle diameter \(D\), (1) gives \(D\le qD\). The diameter is therefore zero, and the orbit reaches a fixed point. We may assume instead that the orbit points \(x_i\) are pairwise distinct.

For \(0\le i\le N\), let \(D_{i,N}\) be the diameter of \(\{x_i,\ldots,x_N\}\). Applying (1) to the two predecessors of any pair in that set gives
\[
D_{i,N}\le qD_{i-1,N}\quad (i\ge1),\qquad
D_{i,N}\le q^i D_{0,N}.
\tag{3}
\]
Both cross terms involve indices between \(i-1\) and \(N\). For \(N\ge1\), \(D_{0,N}>0\) and is attained by a pair \(x_0,x_k\), since (3) bounds every other pair by \(qD_{0,N}<D_{0,N}\).

Choose \(m\ge1\) with \(\nu q^m<1\) and fix the reference points \(x_m,\ldots,x_{m+\nu-1}\). If \(N\ge m+\nu-1\) and the maximizing point \(x_k\) lies outside \(\{x_0,\ldots,x_{m+\nu-1}\}\), apply the generalized inequality to \(x_0,x_k\) using these fixed references. The terms involving neither \(x_k\) nor a varying point sum to a fixed constant. The \(\nu\) other terms are distances from \(x_k\) to reference points, each at most \(q^mD_{0,N}\) by (3). If \(k\le m+\nu-1\), the maximizing distance comes from a fixed finite prefix. Thus there is a constant \(C\), independent of \(N\), with
\[
D_{0,N}\le C+\nu q^mD_{0,N}.
\]
Consequently all prefix diameters are bounded by one constant \(B\). Equation (3) gives \(d(x_i,x_j)\le Bq^{\min(i,j)}\), so the orbit is Cauchy.

## A fixed point and convergence

By completeness let \(z\) be a limit. Applying (1) to \(x_n,z\) gives
\[
d(x_{n+1},Tz)\le\lambda\,d(x_n,Tz)+\lambda\,d(z,x_{n+1}).
\tag{4}
\]
Since the last term tends to zero and \(\lambda<1\), this forces \(d(x_n,Tz)\to0\). For example, given \(\varepsilon>0\), choose an index beyond which the last term is at most \((1-\lambda)\varepsilon\). Iterating gives an upper bound \(\lambda^k d(x_n,Tz)+\varepsilon\) at \(k\) later steps.

A Cauchy sequence of pairwise distinct points has at most one limit in these spaces. Indeed, if \(z,w\) are distinct limits, choose \(\nu\) late sequence terms distinct from both and use them as references. The other pair distances in the generalized inequality tend to zero, forcing \(d(z,w)=0\). This is Kostić's Lemma 2.1 for \(\nu=2\). Therefore \(Tz=z\). If \(z,w\) were both fixed, (1) would give \(d(z,w)\le2\lambda d(z,w)\); hence they coincide.

## Sharpness

On the complete metric space \(\mathbb Z\) with its usual distance, take \(T(x)=x+1\). Ordinary metrics satisfy the generalized Branciari inequalities, and
\[
d(Tx,Ty)=|x-y|
\le \tfrac12\bigl(|x-y-1|+|x-y+1|\bigr)
=\tfrac12\bigl(d(x,Ty)+d(y,Tx)\bigr).
\]
The inequality is the ordinary triangle inequality applied to \(2(x-y)\). The map has no fixed point, so the endpoint and every larger constant fail. The accompanying Lean file checks the endpoint example and the diameter absorption step.
