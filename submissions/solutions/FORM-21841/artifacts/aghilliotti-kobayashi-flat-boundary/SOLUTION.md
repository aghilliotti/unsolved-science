# A product domain counterexample to the non-visible cluster-set conjecture

Bracci and Ökten's Conjecture 3.5 says that any two distinct points in the cluster set of a sequence of non-visible Kobayashi geodesic segments in a bounded convex domain either have their open real segment in the domain or have a real segment in the boundary whose complex line misses the domain. A product of a half disk and a disk disproves this. In the example below the two points can be the endpoint limits themselves. [Conjecture 3.5 and Definition 3.4](https://arxiv.org/html/2507.19967v1#S3)

Put

\[
D_+=\bigl\{z\in\mathbb C:|z|<1,\ \operatorname{Im}z>0\bigr\},\qquad
\Omega=D_+\times\mathbb D,
\quad a=-\tfrac12,\quad b=\tfrac12.
\]

This is a bounded convex domain in \(\mathbb C^2\). Its first factor has \([a,b]\) on its flat boundary edge. The map

\[
B(z)=\left(\frac{1+z}{1-z}\right)^2
\]

maps \(D_+\) biholomorphically to the upper half-plane. Indeed, the Möbius factor takes it to the first quadrant, and squaring takes the quadrant to the half-plane. The boundary values at \(a,b\) are \(1/9,9\). The Möbius transformation

\[
M(w)=\frac{9w+1/9}{w+1}
\]

preserves the upper half-plane because it has real coefficients and positive determinant. It sends \(0,\infty\) to \(1/9,9\), respectively. In the usual Kobayashi normalization, \(i e^{2t}\) is a unit-speed geodesic on the imaginary axis in that half-plane. Therefore

\[
\xi(t)=B^{-1}(M(i e^{2t})),\qquad -\infty<t<\infty,
\]

is a unit-speed geodesic in \(D_+\) with limits \(a\) and \(b\) as \(t\to-\infty\) and \(t\to\infty\), respectively. These limits also follow directly by taking the square root in the first quadrant and applying the inverse of the first Möbius transformation. Write \(\eta(t)=\tanh t\) for the unit-speed radial geodesic from 0 toward 1 in the unit disk.

For each integer \(k\ge2\), on \([-k^2,k^2]\) define

\[
\lambda_k(t)=\min\{k,k^2-|t|\},\qquad
\widetilde\gamma_k(t)=\bigl(\xi(t),\eta(\lambda_k(t))\bigr).
\]

Affinely reparametrize \(\widetilde\gamma_k\) to \([0,1]\) to get \(\gamma_k\). The phase \(\lambda_k\) is nonnegative and 1-Lipschitz. The first coordinate has Kobayashi distance \(|t-s|\) between times \(s,t\), while the second coordinate has distance \(|\lambda_k(t)-\lambda_k(s)|\le |t-s|\). Because the product Kobayashi distance is the maximum of the factor distances, the distance on \(\widetilde\gamma_k\) is exactly \(|t-s|\). The product infinitesimal Kobayashi norm is also the maximum of the factor norms. The first coordinate has unit speed and the second has speed at most one almost everywhere. The curve is absolutely continuous on each finite interval and its infinitesimal length on every subinterval equals its endpoint distance. This checks the paper's precise real geodesic definition. The same product formulas are used in the source's Example 3.2. [Bracci and Ökten, §2 and Example 3.2](https://arxiv.org/html/2507.19967v1#S3)

The endpoints converge to distinct points \(P=(a,0)\) and \(Q=(b,0)\), since \(\lambda_k(\pm k^2)=0\). The curves eventually avoid any compact \(K\subset\subset\Omega\). On the central portion \(|t|\le k^2-k\), the second coordinate is the constant \(\eta(k)\to1\) and eventually misses the compact second projection of \(K\). On the complementary portions the first coordinate tends uniformly to \(a\) or \(b\), by the two limits of \(\xi\) and the fact that \(k^2-k\to\infty\). It therefore eventually misses the compact first projection of \(K\). This proves both requirements of Definition 3.4.

Taking the times 0 and 1 for the reparametrized curves gives \(P,Q\in\Gamma(\{\gamma_k\})\). Their closed real segment \([a,b]\times\{0\}\) lies entirely in \(\partial\Omega\). Their complex affine line, however, is \(\mathbb C\times\{0\}\), which meets \(\Omega\) at \((i/2,0)\). Both alternatives in the conjecture fail.

In the round bidisk the two alternatives hold for every distinct boundary pair, whether or not the pair belongs to a non-visible cluster set. If the points share a coordinate of modulus one, their complex line keeps that coordinate fixed and misses the bidisk. Otherwise strict convexity of the planar disk puts both coordinates of every strict convex combination in their open disks. The half-disk product is biholomorphic to the bidisk, so the asserted cluster-set property depends on the Euclidean boundary geometry even among biholomorphic bounded convex domains.

The source's Example 3.2 already constructs escaping real geodesics in the bidisk with limiting endpoints \((-1,0),(1,0)\). Those endpoints have their open segment inside the bidisk. The conformal change in the first factor preserves the Kobayashi phenomenon and puts the endpoints on the same flat real boundary edge, which changes the line condition of the conjecture. This result concerns the general bounded convex conjecture. Ökten’s Theorem 11 gives a stronger conclusion under \(C^{1+\epsilon}\) boundary regularity, and Nikolov's later result establishes visibility for bounded strictly convex domains. The product above has corners and boundary line segments. [Bracci and Ökten, Example 3.2 and discussion after Conjecture 3.5](https://arxiv.org/html/2507.19967v1#S3) [Ökten, Theorem 11](https://doi.org/10.1007/s12220-024-01804-5) [Nikolov, *Kobayashi visibility of strictly convex domains*](https://arxiv.org/abs/2610.12502)
