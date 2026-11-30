# A rational-gap compact set with no nonlinear polynomial presentation

**Source.** Problem 9 of Alpan and Goncharov, *Some Open Problems Concerning Orthogonal Polynomials on Fractals and Related Questions*, DRNA 10 (2017), pp. 13–17, §3, printed p. 16. For a regular nonpolar real compact set $K$, the problem assumes rational $\mu_K([\min K,c])$ at every $c\notin K$. It asks whether $K$ must be a polynomial generalized Julia set and whether it must have the specified nested admissible-polynomial presentation. Both answers are negative. [Published problem](https://drna.padovauniversitypress.it/system/files/papers/AlpanGoncharov_DRNA2017.pdf#page=4)

We construct such a $K$ that cannot even be written as $P^{-1}(L)$ for a complex polynomial $P$ of degree at least two and a compact set $L\subset\mathbb C$.

## An obstruction to polynomial preimages

Write $g_S$ for the Green function with pole at infinity of the unbounded complement of a nonpolar compact set $S\subset\mathbb C$. Suppose $K=P^{-1}(L)$, where $K$ is nonpolar and real and $L$ is compact. The polynomial inverse-image lemma gives
$$
\operatorname{cap}(K)=\left(\frac{\operatorname{cap}(L)}{|a_d|}\right)^{1/d},
\qquad
g_K(z)=\frac{g_L(P(z))}{d}
\quad(z\notin K),
$$
where $d=\deg P$ and $a_d$ is its leading coefficient. The capacity formula gives $\operatorname{cap}(L)>0$. The complements of both sets are connected in this application. To see this for $L$, take any $w_0\in L$. All roots of the monic polynomial $(P-w_0)/a_d$ are real, so its coefficients are real. The same holds with any $w\in L$ in place of $w_0$. Subtracting the monic polynomials shows that $(w-w_0)/a_d$ is real. Thus $L$ lies in a line, as does $K$. The Green functions are harmonic on the respective complements. The real chain rule gives
$$
Dg_K(z)=\frac{1}{d}\,Dg_L(P(z))\circ (v\mapsto P'(z)v).
\tag{1}
$$
[Christiansen–Eichinger–Rubin, *Extremal Polynomials and Sets of Minimal Capacity*, §1, lemma and equations (1.10)–(1.11)](https://link.springer.com/article/10.1007/s00365-024-09690-4)

Assume $g_K$ has infinitely many exterior stationary points, with distinct stationary heights. The set of critical values of $P$ is finite, and so is its full inverse image under $P$. Choose an exterior stationary point $x$ outside that inverse image. Then $w=P(x)$ is a regular value outside $L$, and (1) gives $Dg_L(w)=0$. Its $d$ distinct inverse images are all outside $K$. Each is a stationary point of $g_K$ of height $g_L(w)/d$, a contradiction.

## Constructing a compact set with the obstruction

For $j=0,1,\ldots$ prescribe the slit frequencies and heights
$$
\omega_j=1-2^{-j-2},\qquad h_j=2^{-j-1}.
$$
Use the vertical half-strip $-\pi<\operatorname{Re}w<0$, $\operatorname{Im}w>0$ with slits at $-\pi\omega_j$ of heights $h_j$. All frequencies are distinct and strictly between 0 and 1. The heights are positive and sum to 1.

The inverse Green comb correspondence of Eremenko and Yuditskii gives a compact real set $K$ of positive logarithmic capacity whose complex Green map $\theta$ has this range. The height function on $(-\pi,0)$ is bounded, upper semicontinuous and zero almost everywhere. For each $\epsilon>0$ only finitely many slits have length exceeding $\epsilon$. The regularity criterion in their §4 therefore ensures $g_K$ is continuous and zero on $K$. Affine normalization on the source line makes its convex hull $[0,1]$. Under this change of variables the equilibrium measure is pushed forward and the Green function is composed with the inverse affine map, so the normalization preserves the gap masses and critical heights. [Eremenko–Yuditskii, *Comb functions*, §4, inverse construction and regularity criterion](https://arxiv.org/pdf/1109.1464#page=13)

Volberg and Yuditskii use exactly this normalization of the range half-strip. Their §1.2 constructs the regular compact Widom set from distinct $\omega_j\in(0,1)$ and positive summable $h_j$, and identifies the bounded gaps with the slits and the equilibrium measure with normalized length on the base. Their §2.1 identifies the preimage $c_j$ of the tip $-\pi\omega_j+ih_j$ as a Green critical point in its gap. Equation (2.1) indexes the full set of critical points by those tip preimages, and $g_K(c_j)=h_j$. [Volberg–Yuditskii, *Kotani–Last problem and Hardy spaces on surfaces of Widom type*, §1.2](https://arxiv.org/pdf/1210.7069#page=5) [§2.1 and equation (2.1)](https://arxiv.org/pdf/1210.7069#page=8)

The Cauchy transform $C_K(z)=2\partial_z g_K(z)=\int(z-t)^{-1}\,d\mu_K(t)$ also verifies that the list is exhaustive. For $z=x+iy$ with $y\ne0$ its imaginary part is $-y\int |z-t|^{-2}\,d\mu_K(t)$, which is nonzero. Outside $[0,1]$ on the real axis its integrands have a fixed sign. On a bounded gap, $g_K''(x)=-\int(x-t)^{-2}\,d\mu_K(t)<0$, so the stationary point $c_j$ is unique in that gap. Since the $h_j$ are all distinct, each positive stationary height occurs once. [Eremenko–Yuditskii, §4, equation (9) and the complex Green derivative immediately following it](https://arxiv.org/pdf/1109.1464#page=12)

The mass convention can be read from the Green map. Take its real additive constant so that $\theta(x)=0$ in real part to the right of 1. For any real $x$,
$$
\operatorname{Re}\theta(x)=-\pi\mu_K((x,\infty)),
$$
since the boundary argument of the principal logarithm $\log(x-t+i0)$ is $\pi$ for $t>x$ and $0$ for $t<x$, and $\mu_K$ has no atoms. In the normalization of Eremenko and Yuditskii the real part runs from $-\pi$ to $0$. Adding $\pi$ would express the same coordinate as the left distribution function multiplied by $\pi$. Thus for $x$ in the $j$th bounded gap, $\mu_K((x,\infty))=\omega_j$ and $\mu_K([0,x])=1-\omega_j=2^{-j-2}$. The two unbounded gaps have left masses 0 and 1. The critical heights $h_j$ are pairwise distinct and there are infinitely many of them. This verifies both hypotheses used in the polynomial obstruction. [Eremenko–Yuditskii, §4, equations (9) and (12)](https://arxiv.org/pdf/1109.1464#page=13)

## Application to the two questions

Let $H_n=f_{n+1}\circ\cdots\circ f_2$ for $n\ge1$, with $H_0$ the identity. The full family is $H_n\circ f_1$ for $n\ge0$. If the tail family is normal near $f_1(z)$, continuity of $f_1$ gives normality of its pullback near $z$. Conversely, if a subsequence of pullbacks converges spherically locally uniformly on an open $U$ containing $z$, its limit has equal values on points of $U$ in the same fiber of $f_1$. This follows from uniqueness of pointwise limits because the pulled-back functions agree at those points. The limit therefore gives a function on $f_1(U)$. Convergence to that function is locally uniform because $f_1$ maps neighborhoods in $U$ to neighborhoods in $f_1(U)$ by the open mapping theorem. Thus normality descends to $f_1(U)$. Adjoining $H_0$ preserves normality, so
$$
J_{(f_n)}=f_1^{-1}\bigl(J_{(f_{n+1})}\bigr).
$$
This is also Alpan and Goncharov's Theorem 2.1(e) in the regular-sequence setting. If $J_{(f_n)}=K$, surjectivity gives $J_{(f_{n+1})}=f_1(K)$, which is compact. Since $\deg f_1\ge2$, this gives the excluded polynomial preimage. [Alpan–Goncharov, *Orthogonal Polynomials on Generalized Julia Sets*, Theorem 2.1](https://arxiv.org/pdf/1503.07098#page=2) [Schiff, *Normal Families*, Definition 3.1.1 and Corollary 3.1.4](https://zr9558.com/wp-content/uploads/2013/11/joel-l-schiff-normal-families.pdf)

If a nested admissible-polynomial presentation existed, set $L_1=[-1,1]$ and $L_n=(f_n\circ\cdots\circ f_2)^{-1}([-1,1])$ for $n\ge2$. Every $L_n$ is compact. Preimages commute with intersections, so $K=f_1^{-1}(\bigcap_{n\ge1}L_n)$. The nonempty intersection is compact since it lies in $L_1$. This is again the excluded representation for arbitrary coefficients, including admissible polynomials.

## Verification scope and priority

The theorem `alpan_goncharov_problem_9` in [GapObstruction.lean](GapObstruction.lean) explicitly lists its published inputs `CombCorrespondence` and `GreenPullback`. The first packages the inverse comb theorem in Eremenko–Yuditskii §4, including Volberg–Yuditskii’s published identifications of the gaps and all Green critical points. The second is the exterior identity and harmonic differentiability from the general polynomial inverse-image lemma. Lean checks the hypotheses of the comb theorem for the dyadic data, the conversion of right masses into rational left masses for every $c$ outside $K$, and the critical-height obstruction. It also checks the normality pullback for the generalized Julia definition and the preimage manipulation for the nested intersection definition. `Equilibrium` models the finite logarithmic energy minimizer and provides the finite-energy witness to nonpolarity. `RegularGreen` models the normalized positive harmonic function continuous and zero on the compact set.

Totik’s polynomial inverse-image discussion and Mantica’s finite-gap isospectral construction use the finite-interval rational-frequency characterization. Here the comb has infinitely many gaps and the obstruction applies to a first polynomial factor with arbitrary complex coefficients. [Totik, §3](https://publicatio.bibl.u-szeged.hu/4414/1/totikproceedings.pdf#page=5) [Mantica, §4](https://arxiv.org/pdf/1503.03801#page=4)
