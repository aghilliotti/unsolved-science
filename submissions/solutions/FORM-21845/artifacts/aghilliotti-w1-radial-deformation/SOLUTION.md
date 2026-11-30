# A smoothly trivial holomorphic deformation of the resolved conifold

Question 10 of Ballico, Gasparim and Rubilar asks whether the formally rigid complex manifold $W_1=\operatorname{Tot}(\mathcal O_{\mathbb P^1}(-1)\oplus\mathcal O_{\mathbb P^1}(-1))$ has a nontrivial deformation. The answer is yes under their Definition 6. The family below is a holomorphic surjective submersion over the complex unit disc, is globally trivial in the smooth category, and has every noncentral fiber biholomorphically distinct from its central fiber.

## Construction

Use the tautological incidence realization
$$
W_1=\{(\ell,u,v):\ell\in\mathbb P^1,\ u\in\ell\subset\mathbb C^2,\ v\in\ell\subset\mathbb C^2\}.
$$
The two ordinary affine line-coordinate charts identify each chart with $\mathbb C^3$. For $\ell=\operatorname{span}(1,z)$ write $u=a(1,z)$ and $v=b(1,z)$. The overlap with the chart using $\operatorname{span}(\xi,1)$ has transformation $(z,a,b)\mapsto(z^{-1},za,zb)$ for $z\ne0$. This is exactly the transition law of the two copies of the tautological line bundle. Put $R(\ell,u,v)=\|u\|^2+\|v\|^2$, using the squared Euclidean norms on $\mathbb C^2$.

For the open unit disc $\Delta\subset\mathbb C$ set
$$
\mathcal X=\{(t,\ell,u,v)\in\Delta\times W_1: |t|^2R(\ell,u,v)<1\}.
$$
This is open by continuity of $R$. Projection $\pi:\mathcal X\to\Delta$ is holomorphic and a submersion because it is the restriction of a product projection to an open subset. The zero section in each fiber gives surjectivity. The central fiber is all of $W_1$. The map
$$
(t,\ell,u,v)\longmapsto
\left(t,\ell,\frac{u}{\sqrt{1+|t|^2R}},\frac{v}{\sqrt{1+|t|^2R}}\right)
$$
is a diffeomorphism $\Delta\times W_1\to\mathcal X$ over $\Delta$. Its inverse uses the same formula with $1-|t|^2R$ in the denominator, evaluated at the point of $\mathcal X$. The forward radial cost $q=|t|^2R$ becomes $q/(1+q)<1$. The inverse changes the cost to $q/(1-q)$. The two scaling factors cancel. The positive arguments of both square roots and smoothness of $R$ give smoothness also at $t=0$ and at the zero section. Consequently all fibers and the total space are connected.

## The complex structures of the fibers differ

A bounded holomorphic function on $W_1$ restricts in either chart to a bounded entire function on $\mathbb C^3$, which is constant by Liouville's theorem on complex lines. The constants agree on the overlap, so the original function is constant. For $t\ne0$, the function $(\ell,u,v)\mapsto t u_1$ on $\mathcal X_t$ is holomorphic and bounded by 1. It is nonconstant, since on $\ell=\operatorname{span}(1,0)$ it takes distinct values at $(u,v)=((0,0),(0,0))$ and $((1/(2t),0),(0,0))$. This property is invariant under biholomorphisms and distinguishes every noncentral fiber from $W_1$.

## Definition and prior work

The question is stated in §4 immediately after Example 20 specifically discusses deformations without smooth compactifications. Question 10 uses the term “deformations” without the explicitly added compactifiability requirement appearing in Questions 8, 9, 11 and 12. The construction satisfies Definition 6 and gives the smooth global triviality required in the earlier Definition 3.2 of Gasparim, Köppe, Rubilar and Suzuki. Their older definition also uses the wording “holomorphic fiber bundle.” Here the source category is the holomorphic surjective submersion in Definition 6. Theorem 6.1 of the earlier paper proves formal rigidity through $H^1(W_1,TW_1)=0$. In Rubilar's thesis, Theorem 6.1.1 calls $W_1$ rigid using only that cohomology calculation, and the abstract identifies the conclusion as formal rigidity. On every relatively compact part of $W_1$ the family is the product over a sufficiently small disc, consistent with formal rigidity. For every neighborhood of zero in the parameter disc, the restricted family still contains a noncentral fiber with a different biholomorphism type. Nontriviality here concerns families of whole fibers under Definition 6. Gasparim and Rubilar make the convention explicit in Remark 2.4 of the paper supplying that definition, where a deformation is trivial if its fiber is biholomorphic to the original manifold.

The separate compactifiable version of the question is outside this result. In fact the noncentral fibers here cannot be Zariski-open analytic subsets of compact complex spaces. After normalization a bounded holomorphic function would extend over the analytic boundary by the Riemann extension theorem, and then be constant on the relevant connected compact component.

Buchweitz and Flenner, Example 3.4.20, give the one-dimensional holomorphic family $\{(z,t):|zt|<1\}$ and use Liouville's theorem to distinguish its disc fibers from the central plane. The construction above extends their example to the two twisted tautological summands of $W_1$. It also gives an explicit smooth trivialization over the entire parameter disc.

Gasparim and Rubilar discuss a plane-to-punctured-plane family with changing smooth type in their Example 2.1 and exclude it with Definition 2.3. Winkelmann, §3, gives plane–disc deformations via a continuous real-parameter family of complex structures on a fixed smooth surface. Coskun's noncompact example for Brody's theorem also uses the radius cutoff $|zw|<1$ over a complex parameter disc and puts a bounded disc over zero.

- Ballico–Gasparim–Rubilar, [arXiv:2004.11299v2, Definition 6 and Question 10](https://arxiv.org/abs/2004.11299), [publisher DOI](https://doi.org/10.1007/s40863-021-00213-8).
- Gasparim–Köppe–Rubilar–Suzuki, [arXiv:1612.09519, Definition 3.2 and Theorem 6.1](https://arxiv.org/abs/1612.09519).
- Gasparim–Rubilar, [arXiv:1908.09045, Example 2.1, Definition 2.3 and Remark 2.4](https://arxiv.org/abs/1908.09045).
- Buchweitz–Flenner, [*Deformation Theory*, Example 3.4.20, pp. 74–75](https://grk1670.math.uni-hamburg.de/moduli2013/BuchweitzFlenner-Defotheory.pdf).
- Winkelmann, [arXiv:1410.7086, §3](https://arxiv.org/abs/1410.7086).
- Rubilar, [institutional thesis, abstract and Theorem 6.1.1](https://repositorio.ucn.cl/server/api/core/bitstreams/aca009ae-0f16-48f7-a7d1-63e88d5d63cb/content).
- Coskun, [noncompact disk-family example](https://homepages.math.uic.edu/~coskun/snowbird.pdf).

## Verification

`AtlasRadial.lean` proves the two-chart transition and its inverse, preservation of the radial inequality on overlap, openness, the projection's surjective complex derivative, the forward and inverse radial formulas with their real smoothness, and the exact bounded-holomorphic-function separation for each nonzero parameter. The manuscript identifies the atlas with the two tautological summands and glues the chartwise conclusions. The optional compactifiability observation uses the classical Riemann extension theorem.

From the repository root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-21845/artifacts/aghilliotti-w1-radial-deformation/AtlasRadial.lean`.
