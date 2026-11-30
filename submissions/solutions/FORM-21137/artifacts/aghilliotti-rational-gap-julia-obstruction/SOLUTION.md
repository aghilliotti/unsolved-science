# A rational-gap compact set with no nonlinear polynomial presentation

**Source.** Problem 9 of Alpan and Goncharov, *Some Open Problems Concerning Orthogonal Polynomials on Fractals and Related Questions*, DRNA 10 (2017), pp. 13–17, §3, printed p. 16. For a regular nonpolar real compact set $K$, the problem assumes rational $\mu_K([\min K,c])$ at every $c\notin K$. It asks whether $K$ must be a polynomial generalized Julia set and whether it must have the specified nested admissible-polynomial presentation. Both answers are negative. [Published problem](https://drna.padovauniversitypress.it/system/files/papers/AlpanGoncharov_DRNA2017.pdf#page=4)

We construct such a $K$ that cannot even be written as $P^{-1}(L)$ for a complex polynomial $P$ of degree at least two and a compact set $L\subset\mathbb C$.

## An obstruction to polynomial preimages

For a nonpolar compact set $S\subset\mathbb C$, let $g_S$ denote its Green function with pole at infinity, and let $G_S(z)=2\partial_z g_S(z)$ on its unbounded complementary domain. Thus at each such $z$,

$$
G_S(z)=\int (z-t)^{-1}\,d\mu_S(t),\qquad
2\partial_z=\partial_x-i\partial_y.
$$

Suppose $K=P^{-1}(L)$ with $d=\deg P\ge2$. The polynomial preimage identity gives $g_K(z)=g_L(P(z))/d$. Differentiating in the exterior gives

$$
G_K(z)=G_L(P(z))P'(z)/d.
\tag{1}
$$

For completeness, $L$ is nonpolar since the inverse image of a polar set under a nonconstant polynomial is polar. Polynomial preimages of polar sets are polar by composing a subharmonic polar-set witness with the polynomial. The Green identity follows by composing $g_L$ with $P$, then dividing by $d$. The result is positive and harmonic on the exterior, is bounded near finite boundary points, has logarithmic coefficient one at infinity, and vanishes quasi-everywhere on the compact set. These are the Green-function uniqueness conditions. Boundary boundedness follows from the equilibrium-potential formula, whose logarithmic kernel is bounded above on compact sets. Here both exteriors are the entire complements. For $K\subset\mathbb R$ this follows from its lying on a line. For $L$, choose $w_0\in L$ and divide $P(z)-w_0$ by its leading coefficient. This monic polynomial has all roots real, hence real coefficients. For another $w\in L$ the analogous monic polynomial again has real coefficients, so $w-w_0$ divided by the same leading coefficient is real. Thus $L$ also lies on a line. The gradient identity is the complex chain rule applied to the Green identity. The classical polynomial preimage formula is also used in [Ransford, *Potential Theory in the Complex Plane*, proof of Theorem 5.2.5](https://doi.org/10.1017/CBO9780511623776) and, for connected targets, in [Schiefermayr–Sète, equations (3.6)–(3.7)](https://doi.org/10.1007/s40315-022-00462-4).

Assume $g_K$ has infinitely many exterior stationary points, with distinct stationary heights. The set of critical values of $P$ is finite, and so is its full inverse image under $P$. Choose an exterior stationary point $x$ outside that inverse image. Then $w=P(x)$ is a regular value outside $L$, and (1) gives $G_L(w)=0$. Its $d$ distinct inverse images are all outside $K$. Each is a stationary point of $g_K$ of height $g_L(w)/d$, a contradiction.

## Constructing a compact set with the obstruction

For $j=1,2,\ldots$ prescribe slit locations and heights

$$
\theta_j=\pi 2^{-j-1},\qquad h_j=2^{-j}.
$$

In the open vertical half-strip $0<\operatorname{Re} w<\pi$, $\operatorname{Im}w>0$, remove the segments $\{\theta_j+iy:0<y\le h_j\}$. Eremenko and Yuditskii's converse comb correspondence supplies a nonpolar compact real set $K$ whose normalized complex Green function $\Phi$ maps the upper half-plane onto this region. The slit-height function is bounded and upper semicontinuous, vanishes almost everywhere, and has only finitely many slits of height at least any given $\epsilon>0$. The regularity criterion in the same section gives continuity of $g_K=\operatorname{Im}\Phi$ across the real line, with $g_K=0$ on $K$. We choose the additive real constant so that the boundary real part of $\Phi$ is $\pi\mu_K((-\infty,x])$. Indeed, for the principal logarithm on the upper half-plane, $i\int \log(z-t)\,d\mu_K(t)$ has real boundary value $-\pi\mu_K((x,\infty))$. The equilibrium measure has no atoms, so adding $\pi$ gives the stated normalization. [Eremenko–Yuditskii, *Comb functions*, §4, pp. 12–16](https://arxiv.org/pdf/1109.1464#page=12)

Each bounded gap of $K$ has constant $\operatorname{Re}\Phi$ and zero endpoint heights. Within a gap, $g_K$ is positive and strictly concave by

$$
\frac{d^2}{dx^2}g_K(x)=-\int (x-t)^{-2}\,d\mu_K(t)<0.
$$

Consequently its complex Green image is a portion of a vertical slit and it has a unique maximum. Conversely, the comb boundary is locally connected on the sphere, so its conformal map extends continuously to the boundary of the closed upper half-plane on the sphere. The extension maps onto the comb closure and takes infinity to infinity. In particular, every finite slit tip has a finite real preimage. Its positive height and interior real coordinate put it in a bounded gap. There is at most one gap with that real coordinate. If two distinct gaps had equal cumulative mass, the distribution function would be constant between their interior points. Every interior point of that intervening interval would then be outside the support of $\mu_K$, which equals $K$ for this regular real compact set. The two gaps would be one. Thus the heights at the unique gap maxima are exactly the distinct $h_j$, and the plateau masses are exactly $2^{-j-1}$. For the two unbounded complementary intervals the cumulative masses are 0 and 1. All masses required by Problem 9 are rational.

These maxima are precisely the exterior stationary points. At any nonreal $z=x+iy$ the imaginary part of $G_K(z)$ is

$$
-y\int |z-t|^{-2}\,d\mu_K(t),
$$

which is nonzero. On the two unbounded real intervals $G_K$ has fixed nonzero sign, since all denominators have the same sign there. On a bounded gap its zero is exactly the strict maximum just identified. The obstruction therefore applies to this $K$.

## Application to the two questions

For a regular polynomial sequence, Alpan and Goncharov's Theorem 2.1(e) gives $J_{(f_n)}=f_1^{-1}(J_{(f_{n+1})})$. The equality also follows from the definition by normality for any polynomial sequence. Write each composition after the first as $H_n\circ f_1$, where $H_n$ is the tail composition. Normality of the tail family near $w=f_1(z)$ implies normality of the pullback family near $z$. Conversely, suppose the pullback family is normal in a neighborhood of $z$. Choose a closed disk inside that neighborhood with $z$ in its interior. Its image under $f_1$ contains a neighborhood of $w$ by the open mapping theorem. For any sequence of tail compositions, choose a subsequence of pullbacks converging locally uniformly in the spherical metric. On the disk this subsequence is uniformly Cauchy in that metric. Every point of the image has a preimage in the disk, so the same subsequence of tail compositions is uniformly Cauchy on a neighborhood of $w$. It thus converges there in the spherical metric to a meromorphic function or the constant infinity. The omitted first composition does not affect normality. This proves the equality of Julia preimages in either definition. If $J_{(f_n)}=K$, surjectivity gives $J_{(f_{n+1})}=f_1(K)$, which is compact. Since $\deg f_1\ge2$, this is the excluded representation. [Alpan–Goncharov, *Orthogonal Polynomials on Generalized Julia Sets*, Theorem 2.1](https://arxiv.org/pdf/1503.07098#page=2)

If a nested admissible-polynomial presentation existed, set $L_1=[-1,1]$ and $L_n=(f_n\circ\cdots\circ f_2)^{-1}([-1,1])$ for $n\ge2$. Every $L_n$ is compact. Preimages commute with intersections, so $K=f_1^{-1}(\bigcap_{n\ge1}L_n)$. The nonempty intersection is compact since it lies in $L_1$. This is again the excluded representation for arbitrary coefficients, including admissible polynomials.

## Verification scope and priority

The Lean file [GapObstruction.lean](GapObstruction.lean) proves the polynomial obstruction from the Green pullback identity and the existence of the listed stationary points. It checks the real Fréchet chain rule for the pullback, the finiteness of the exceptional inverse images, the existence of two distinct roots at a regular level for arbitrary complex degree at least two, and the transfer of stationary points with equal height. The dyadic corollaries check that the exact slit heights give the distinct values needed by the obstruction and that the exact gap labels are rational. The comb correspondence, the Green pullback identity, and the identification of this comb’s stationary points with the specified slit tips are supplied in the manuscript. The cited comb paper constructs Julia-set combs in its Example 2 and illustrates repeated heights in a quadratic family. Totik’s polynomial inverse-image discussion and Mantica’s finite-gap isospectral construction use the finite-interval rational-frequency characterization. Our construction has infinitely many gaps and applies the obstruction to any first complex polynomial factor of degree at least two. [Totik, §3](https://publicatio.bibl.u-szeged.hu/4414/1/totikproceedings.pdf#page=5) [Mantica, §4](https://arxiv.org/pdf/1503.03801#page=4)
