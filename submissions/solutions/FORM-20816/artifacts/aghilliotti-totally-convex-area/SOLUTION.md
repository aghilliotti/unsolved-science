# A totally convex surface that does not minimize area

Section 8 of Burago–Chen–Lu–Qiu asks if a compact submanifold with boundary is area minimizing when it has no intrinsic conjugate points and every ambient shortest path between its points stays in the submanifold. A compact surface in a complete smooth three-manifold can meet both conditions and have an arbitrarily smaller smooth competitor isotopic to it relative to its boundary. [Burago–Chen–Lu–Qiu, *Some open problems of geometric origin*, §8, printed pp. 1251–1252](https://ems.press/content/serial-article-files/54803#page=7)

## A nonpositively curved surface with a short collar

Start with a fixed complete hyperbolic once-punctured torus and choose a cusp neighborhood with metric
$$
 ds^2_{\rm cusp}=du^2+e^{-2u}\,d\theta^2,\qquad
 u\ge0,\quad \theta\in\mathbb R/\ell\mathbb Z
$$
for some $\ell>0$. For instance such a hyperbolic torus is obtained by pairing the opposite sides of a regular ideal hyperbolic quadrilateral. Its truncated core at $u=0$ is a fixed compact connected Riemannian surface with intrinsic diameter $d_0<\infty$ and area $A_0>0$. This uses only the standard finite-area hyperbolic cusp model.

Let $T>1$. Use the usual smooth increasing step $B(x)$ which equals zero for $x\le0$ and one for $x\ge1$, and take $\chi_T(u)=1-B(3(u-T)-1)$. This cutoff equals one near and to the left of $T$ and zero near and to the right of $T+1$. Set $g_T(u)=e^{-u}$ for $u\le T$, and for $u\ge T$ set
$$
 g_T(u)=e^{-T}-\int_T^u e^{-s}\chi_T(s)\,ds.
$$
The expressions agree on a neighborhood of $T$, so $g_T$ is smooth. It is everywhere positive, satisfies $g_T''\ge0$, and is constant, equal to $\epsilon_T$, for $u\ge T+1$. Indeed $g_T'(u)=-e^{-u}\chi_T(u)$, and
$$
 e^{-(T+1)}\le\epsilon_T\le e^{-T}.
$$
Equip the fixed torus with the metric $du^2+g_T(u)^2\,d\theta^2$ in the end and the original hyperbolic metric elsewhere. Denote the complete smooth surface by $S_T$. Its Gaussian curvature in the end is $-g_T''/g_T\le0$. Beyond $T+1$ there is a flat product cylinder.

Let $\Sigma_T$ be the truncation at $u=T+2$, with boundary length $L_T=\ell\epsilon_T$. Its intrinsic area $A_T$ is at least $A_0$. Radial paths from end points to the fixed core give $\operatorname{diam}(\Sigma_T)\le d_0+2(T+2)$.

The map that fixes $\Sigma_T$ and clamps the cylindrical coordinate outside it to $T+2$ does not increase curve length. It strictly decreases the length of any piecewise smooth path with endpoints in $\Sigma_T$ that leaves $\Sigma_T$. Indeed, wherever the path is outside, the original speed is $\sqrt{u'^2+\epsilon_T^2\theta'^2}$ and the new speed is $|\epsilon_T\theta'|$. An excursion has $|u'|>0$ on a set of positive measure in the exterior. Thus every shortest path between points of $\Sigma_T$ in $S_T$ stays in $\Sigma_T$.

Curvature $K\le0$ implies absence of intrinsic conjugate points. Along a unit-speed geodesic on a surface, a normal Jacobi component $J$ is scalar and satisfies $J''+KJ=0$. If it vanishes at the endpoints, integration by parts gives $\int (J')^2=\int KJ^2\le0$, hence it vanishes identically. The tangent Jacobi component is affine and also vanishes. This argument applies to the induced metric, including the flat neighborhood of the boundary.

## Ambient shortening

Set $D=d_0+2(T+2)+1$ and $H=D+1$. For $\sigma\in(0,1)$ put $\eta(\tau)=1-(1-\sigma)B(\tau-D)$. It equals one throughout $[-D,D]$ and equals $\sigma$ at $H$. Define the smooth ambient metric on $\mathbb R_\tau\times S_T$ by
$$
 G=d\tau^2+\eta(\tau)^2 g_{S_T}.
$$
It dominates a positive constant times the complete product metric and is complete. Identify the source surface with $\{0\}\times\Sigma_T$.

An ambient path between points of this surface that leaves $[-D,D]\times S_T$ has length at least $2D$, since its time coordinate returns to zero. This exceeds the intrinsic diameter of $\Sigma_T$. A path staying inside the slab is measured by the ordinary product metric. Projecting to $\tau=0$ does not increase its length, and strictly decreases it unless its time coordinate is constant. The preceding cylindrical clamp gives an additional strict decrease if the projected curve leaves $\Sigma_T$. Every ambient shortest path between source-surface points therefore remains entirely in the source surface, with the same intrinsic length. No uniqueness of shortest paths is asserted. The construction also allows any prescribed width of the unchanged normal product neighborhood: add that fixed width to $D$. This adds only a fixed multiple of $e^{-T}$ to the area estimate below.

## Smooth competitor of smaller area

On the flat inner collar of width one, use the inward distance $w=T+2-u\in[0,1]$. Use $h(w)=HB(3w-1)$, which is smooth and nondecreasing, with value zero near $0$ and $H$ near $1$. Extend it by $H$ on the remaining surface. The graph $\Sigma'_T=\{(h(y),y):y\in\Sigma_T\}$ is a smooth embedded surface with the same boundary and the same intrinsic topological type. The graphs of $s h$ for $0\le s\le1$ give a smooth isotopy relative to the boundary.

On the core outside the collar the area is at most $\sigma^2 A_T$. On the collar the area density in $(w,\theta)$ is
$$
 \epsilon_T\,\eta(h)\sqrt{\eta(h)^2+h'^2}
 \le \epsilon_T(1+h').
$$
This follows by computing the two diagonal coefficients of the induced graph metric and using $0<\eta\le1$, $h'\ge0$. Integration gives
$$
 \frac{\operatorname{Area}(\Sigma'_T)}{\operatorname{Area}(\Sigma_T)}
 \le \sigma^2 + \frac{L_T(1+H)}{A_0}
 \le \sigma^2+\frac{\ell}{A_0} e^{-T}\bigl(d_0+2(T+2)+3\bigr).
$$
The second term tends to zero. Choosing first $\sigma$ and then $T$ makes the ratio smaller than any prescribed positive number. In particular the source surface is not area minimizing.

## Scope and prior work

Ivanov's related Question 1.1 asks that every pair have a **unique** ambient minimizing geodesic, and explains how its hypothesis implies disk topology and makes all intrinsic geodesics minimizing. The printed 2026 problem instead quantifies over the locations of all shortest paths and asks separately for absence of conjugate points. Our connected source surface has genus one and satisfies those printed conditions. For a direct distinction, choose $T$ large enough that $L_T/2<2$. Two antipodal boundary points have both flat boundary semicircles minimizing. A path reaching the far edge of the width-one collar must pay at least two units of radial travel, and a path staying in the collar has length at least $L_T/2$ from the shortest angular distance. The two semicircles remain minimizing in the ambient metric by total convexity. The older unique-geodesic question is independent of this counterexample. The cited two-dimensional minimal-filling result [58] is also a disk theorem. Its hypotheses require unique geodesics between interior points or an extension to a complete metric without conjugate points on $\mathbb R^2$. The source surface here is a once-holed torus and only intrinsic nonpositive curvature is used. Burago–Ivanov's earlier negative examples concern Holmes–Thompson area in normed spaces, while their positive minimal-filling results cover compact regions with metrics close to a simple hyperbolic metric. The present construction uses Riemannian area and yields a smooth isotopic competitor with the original boundary. [Ivanov, *Volume comparison via boundary distances*, §1.1](https://arxiv.org/abs/1004.2505) · [Ivanov, *On two-dimensional minimal fillings*, Theorem 0.1](https://www.pdmi.ras.ru/~svivanov/papers/filling.pdf) · [Burago–Ivanov, *Symplectic filling volume*](https://annals.math.princeton.edu/2002/156-3/p07) · [Burago–Ivanov, *Area minimizers and boundary rigidity of almost hyperbolic metrics*](https://doi.org/10.1215/00127094-2142529)


Burago's 2022 slides, page 2, present the same two hypotheses and assert the codimension-one case without a proof. The example above lies in codimension one and contradicts that assertion as written. Tchuiaga's 2025 conference abstract gives a spherical-cap example under its intrinsic-only definition. It describes the Euclidean calibrated case and discusses earlier normed-space examples in connection with the ambient definition. [Burago, slides, p. 2](https://glivshyts6.math.gatech.edu/burago_slides.pdf#page=2) · [Tchuiaga, AGMA 2025 abstracts, printed p. 111](https://card-file.ontu.edu.ua/server/api/core/bitstreams/be1ec311-2a83-4802-be24-b89cb150f198/content#page=112)

## Exact verification

`CollarArea.lean` verifies the explicit smooth cutoff and cusp coefficient, its nonnegative second derivative, the product speed comparisons and the returning-height length bound, the scalar Jacobi equation with nonpositive curvature, and the exact explicit collar integral and arbitrarily small area ratio. These checks use the actual scalar functions in the construction. The smooth surface and embedding are identified with the charts above using the standard hyperbolic cusp, warped curvature, Riemannian length and graph area formulas.

From the repository root run:

```sh

python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20816/artifacts/aghilliotti-totally-convex-area/CollarArea.lean

```
