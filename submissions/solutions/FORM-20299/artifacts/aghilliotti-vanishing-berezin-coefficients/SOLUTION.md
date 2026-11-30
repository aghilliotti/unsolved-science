# Vanishing Berezin transforms do not force boundary-vanishing Sobolev coefficients

Perälä, Taskinen and Virtanen, *New results and open problems on Toeplitz operators in Bergman spaces*, New York J. Math. 17a (2011), 147–164, §6 Problem 8, ask whether vanishing Berezin transform at the unit-circle boundary forces a boundary-vanishing coefficient representation of the same order in their negative-order weighted Sobolev class. We give a negative answer for every positive integer order \(m\), even for a smooth, integrable symbol. [Published source, p. 162](https://nyjm.albany.edu/j/2011/17a-9v.pdf#page=16)

## Setting and assertion

Let \(\mathbb D\) denote the unit disc, \(\nu(w)=1-|w|^2\), and \(dA\) denote area normalized by \(1/\pi\). The representation in the question is
\[
a=\sum_{|\alpha|\le m}(-1)^{|\alpha|}D^\alpha b_\alpha,
\qquad
b_\alpha/\nu^{|\alpha|}\in L^\infty(\mathbb D).
\]
The requirement under investigation is
\[
\lim_{r\uparrow1}\operatorname*{ess\,sup}_{r<|w|<1}
      |b_\alpha(w)|/\nu(w)^{|\alpha|}=0
\quad\text{for every }\alpha.
\]
The dual identity for compactly supported smooth test functions \(f\) is
\(\langle f,a\rangle=\sum_\alpha\int b_\alpha D^\alpha f\,dA\). The paper defines \(\widetilde a(z)=\langle |k_z|^2,a\rangle\), where \(k_z(w)=(1-|z|^2)/(1-\bar zw)^2\).

## Construction and local lower bound

Fix \(m\geq1\). For \(j\geq1\) take
\[
t_j=2^{-j},\qquad w_j=1-t_j,\qquad
\delta_j=t_j^{1+1/m}/16,\qquad B_j=B(w_j,\delta_j).
\]
The balls are in \(\mathbb D\), are pairwise disjoint, and escape every compact subset. In fact \(\delta_j\le t_j/16\) and consecutive centers are \(t_j/2\) apart, whereas the sum of their radii is at most \(3t_j/32\). For every \(w\in B_j\), the triangle inequality gives \(t_j/2\le\nu(w)\le4t_j\).

Choose a real smooth compactly supported function \(\psi\) in the open unit disc with \(\partial_x^m\psi\) nonzero. For example take a nonzero product of two one-variable smooth bumps supported in \((-1/3,1/3)\). If an \(m\)th derivative of a nonzero one-variable compactly supported function vanished everywhere, its function would be a polynomial and hence zero. Define
\[
F=\partial_x^m\psi,\qquad
b(w)=\sum_{j\ge1}t_j^m F((w-w_j)/\delta_j),\qquad
a=(-1)^m\partial_x^m b .
\]
The sum is locally finite and smooth. The single coefficient \(b\) satisfies \(|b|\le 2^m\|F\|_\infty\nu^m\), so \(a\in W_\nu^{-m,\infty}\) using its representation at \(\alpha=(m,0)\). The classical function \(a\) is integrable, since its \(L^1\) mass in \(B_j\) is at most a constant times \(t_j^m\delta_j^{2-m}=16^{m-2}t_j^{1+2/m}\).

Test with \(\psi_j(w)=\psi((w-w_j)/\delta_j)\). Disjointness and the change of variables \(w=w_j+\delta_j u\) give
\[
\langle \psi_j,a\rangle =
t_j^m\delta_j^{2-m}\int_{\mathbb D}|F(u)|^2\,dA(u)
=:c\,t_j^m\delta_j^{2-m},\qquad c>0.
\]
At the same time
\[
\|\psi_j\|_{W_\nu^{m,1}}
\le \sum_{|\alpha|\le m}(4t_j)^{|\alpha|}
       \delta_j^{2-|\alpha|}\int_{\mathbb D}|D^\alpha\psi(u)|\,dA(u)
\le C\, t_j^m\delta_j^{2-m},
\]
where \(C=\sum_{|\alpha|\le m}4^{|\alpha|}\int|D^\alpha\psi|\,dA\); the last step uses \(\delta_j\le t_j\). For any representation satisfying the requested boundary conditions, its finitely many weighted coefficient suprema over \(B_j\) tend jointly to zero. The dual identity for \(\psi_j\) would then give \(|\langle\psi_j,a\rangle|\le o(1)\|\psi_j\|_{W_\nu^{m,1}}\), contradicting the strictly positive lower ratio \(c/C\). This conclusion excludes every allowed representation of order \(m\).

## Uniform vanishing of the Berezin transform

Write \(K_z(w)=|k_z(w)|^2=(1-|z|^2)^2/|1-\bar zw|^4\). The Leibniz rule on the two reciprocal quadratic factors yields, for a constant \(A_m\) depending only on the order,
\[
|\partial_x^m K_z(w)|
\le A_m\, K_z(w)|z|^m/|1-\bar zw|^m .
\]
For instance the \(l\)th derivative of \((1-\bar zw)^{-2}\) multiplies by \((l+1)!\bar z^l(1-\bar zw)^{-l}\). As \(|1-\bar zw|\ge 1-|w|\ge\nu(w)/2\), the product \(\nu(w)^m|\partial_x^mK_z(w)|\) is at most \(2^m A_m K_z(w)\). The exact inequality
\[
|1-\bar zw|^2=(1-|z|^2)(1-|w|^2)+|z-w|^2
\]
also gives \(K_z(w)\le\nu(w)^{-2}\). Those estimates apply uniformly in \(z\) throughout the disc. The contribution to \(\int b(w)\partial_x^mK_z(w)\,dA(w)\) of \(B_j\) is consequently bounded in absolute value by a constant times \((\delta_j/t_j)^2=2^{-2j/m}/256\), a summable sequence. In each fixed ball, \(|w|\) is bounded strictly below 1, so all denominators in the derivative formulas stay uniformly away from zero and the factor \((1-|z|^2)^2\) tends to zero. A finite head therefore vanishes as \(|z|\uparrow1\), while the remaining tail is uniformly small by the summed bound. The integral is precisely the dual pairing defining \(\widetilde a\), hence \(\widetilde a(z)\to0\).

This separates the vanishing transform in §3.3 from the weighted coefficient condition (3.5). The authors previously proved that the coefficient condition suffices for compactness. [Perälä–Taskinen–Virtanen, *Toeplitz operators with distributional symbols on Bergman spaces*](https://doi.org/10.1017/S001309151000026X)

Sam Looi, Proposition 6.1, proves that for every globally integrable symbol in a finite-order class of this kind, the Toeplitz operator on the unweighted Hilbert Bergman space is compact exactly when the Berezin transform vanishes at the boundary. That proposition applies to our examples, so they are compact as operators on that space, while they still fail the same-order coefficient representation. Looi explicitly leaves the representation part of Problem 8 unsettled and shows that his smooth noncompact examples lie outside all the finite-order weighted Sobolev classes. [Looi, arXiv:2608.09131v1, §6](https://arxiv.org/pdf/2608.09131v1#page=22)

## Exact first-order verification

The accompanying Lean file verifies a second, explicit order-one instance using squares with half-side \(\delta_j=t_j^2/16\), \(t_j=2^{-(j+1)}\) for \(j\ge0\). On the reference square \([-1,1]^2\), put \(\phi(u)=(1-u^2)^2\) and \(P(u,v)=\phi(u)\phi(v)\). Extend \(\phi\) by zero away from \([-1,1]\). The values of both \(\phi\) and \(\phi'\) at the two endpoints are zero, so the extension is \(C^1\) and its weak second derivative is the bounded piecewise classical one. The tests are the rescaled copies of \(P\), and the horizontal coefficient on square \(j\) is \(t_j\phi'(u)\phi(v)\) in its affine coordinates. It is continuous and vanishes at the sides. Its weak horizontal derivative is piecewise polynomial and integrable, by the same summable \(t_j\delta_j\) estimate as above. This construction meets the distributional and function wording in Problem 8.

Lean proves the squares lie in the disc and are disjoint, derives the actual rational kernel and its horizontal derivative bounds, and shows convergence of the exact series of patch-kernel integrals at the circle. The affine substitution from each square to the reference square is checked. Lean evaluates the positive normalization exactly as
\[
\int_{-1}^1\int_{-1}^1 \{\phi'(u)\phi(v)\}^2\,dv\,du
   =65536/33075
\]
using antiderivatives, and proves no candidate triple of coefficient functions can match all physical patch test integrals and have their weighted suprema tending to zero.

To connect these integral statements to the published definitions, a \(C^1\) compactly supported square test belongs to \(W_\nu^{1,1}\). The equality with smooth tests extends to it by the density stated in §2.1 and weighted Hölder bounds. For coefficients with vanishing essential suprema, pass to real parts and change the three coefficient functions on a null set. One may take the union of the exceptional null sets for all squares and all rational positive tolerances. Values set to zero there give the pointwise tail bounds used by Lean, without affecting any two-dimensional integral. The planar integrals equal the iterated square integrals by Fubini. The factor \(1/\pi\) for normalized area cancels in the test pairings and does not change the boundary vanishing proof. The full statement for all positive orders and its smooth examples are proved above.
