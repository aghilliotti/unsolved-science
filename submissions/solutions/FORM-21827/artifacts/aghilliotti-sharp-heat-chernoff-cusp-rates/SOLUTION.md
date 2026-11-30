# Sharp heat Chernoff rates for the two cusp families

Katalova, Nikbakht and Remizov ask in Section 2.2 what rates occur for initial data outside the smoothness hypotheses of their abstract estimate. Sections 3.1 and 4 study this question numerically for the heat schemes \(G,S\) and two families indexed by a cusp exponent \(\xi\). The following result gives the exact rates for those families, including contributions from frequencies near the reciprocal lattice. [Source, Sections 2.2, 3.1 and 4](https://arxiv.org/abs/2301.05284v5)

For sufficiently smooth initial data, the orders \(n^{-1}\) and \(n^{-2}\) agree with the general Chernoff upper estimates of Galkin and Remizov. The new terms below quantify what happens at the lattice frequencies when the Fourier transform has a power-law tail. The 2026 continuation by the source authors identifies regimes outside those smooth-data estimates. [Galkin–Remizov 2022](https://doi.org/10.4213/mzm13292) [Galkin–Remizov, Theorem 3.1](https://doi.org/10.1007/s11856-024-2678-x) [2026 author presentation](https://www.mathnet.ru/eng/present51968)

Fix \(t>0\) and let \(H_t=e^{t\partial_x^2}\). For \(C=G,S\) write \(p=1,2\), respectively, and \(d_n(C,f)=\|C(t/n)^nf-H_tf\|_\infty\). For \(f(x)=|\sin x|^\xi\) or \(f(x)=e^{-|x|^\xi}\), with \(\xi>0\), the rates are
\[
d_n(C,f)=
\begin{cases}
\Theta(n^{-\min(p,(1+\xi)/2)}),&\xi\text{ not an even integer},\\
\Theta(n^{-p}),&\xi\text{ an even integer}.
\end{cases}
\]
In the cusp-dominant range \((1+\xi)/2<p\), the normalized error has a nonconstant periodic leading profile in the reciprocal lattice frequency for the trigonometric family. It has a constant leading coefficient for the exponential family. The formula applies at the paper's \(t=1/2\) and at every other fixed positive time.

## Symbols and the central band

In the two cases put
\[
(\beta,s,p,\kappa)=(1/2,2,1,-1/6)\quad\text{or}\quad
(1/3,\sqrt6,2,1/15).
\]
The Fourier multiplier of the approximant is \(m(s\sqrt{t/n}\,\omega)^n\), where \(m(w)=1-\beta+\beta\cos w\). It is nonnegative. Put \(\Omega_n=2\pi/(s\sqrt{t/n})\), and let the central band be \(|\omega|<\Omega_n/2\), choosing one side at an endpoint if needed.

The Taylor series of \(m(s\sqrt y)\) agrees with \(e^{-y}\) through degree \(p\) and differs at degree \(p+1\) by \(\kappa y^{p+1}\). Therefore at each fixed \(\omega\),
\[
n^p\big(m(s\sqrt{t/n}\,\omega)^n-e^{-t\omega^2}\big)
\longrightarrow
\kappa t^{p+1}\omega^{2p+2}e^{-t\omega^2}.
\tag{1}
\]
To justify integration and summation, on \(|w|\le\pi\) both \(m(w)\) and \(e^{-\beta w^2/2}\) are bounded above by \(e^{-c w^2}\) for some \(c>0\), using \(1-\cos w\ge 2w^2/\pi^2\). Their difference has magnitude at most \(K|w|^{2p+2}\), by Taylor expansion at zero and continuity on the whole interval. The difference-of-powers factorization then bounds the absolute value of the left side of (1) by a constant times \(|\omega|^{2p+2} e^{-c' t\omega^2}\) on the central band when \(n\ge2\). Thus the central band contributes \(n^{-p}L_{C,f}+o(n^{-p})\) uniformly in \(x\), where \(L_{C,f}\) is the inverse Fourier transform or Fourier series with multiplier \(\kappa t^{p+1}\omega^{2p+2}e^{-t\omega^2}\) applied to \(f\).

In particular the same central calculation applies to Schwartz initial data. In that case the off-center bands below are smaller than every inverse power of \(n\), and the exact limits are
\[
n\,d_n(G,f)\longrightarrow (t^2/6)\|\partial_x^4 H_tf\|_\infty,\qquad
n^2d_n(S,f)\longrightarrow (t^3/15)\|\partial_x^6 H_tf\|_\infty.
\]
This covers the nonzero smooth exponential profiles in Section 3.4.3. These constants are positive for nonzero Schwartz data, by their Fourier multipliers.

## Tails of the initial conditions

For the periodic family write \(a_j=\pi^{-1}\int_0^\pi\sin^\xi x\,e^{-2ijx}\,dx\), so \(\omega=2j\). Integrating the derivative of \(\sin^{\xi+1}x\,e^{-i(2j-1)x}\) gives
\((\xi+2j)a_j=-(\xi-2j+2)a_{j-1}\). The beta integral at \(j=0\) then yields
\[
a_j=\frac{(-1)^j\Gamma(\xi+1)}
 {2^\xi\Gamma(1+\xi/2-j)\Gamma(1+\xi/2+j)}.
\]
For \(\xi\) not even, the gamma reflection formula and the asymptotic gamma ratio give \(a_j\sim c_\xi |2j|^{-q}\), where \(q=1+\xi>1\) and
\[
c_\xi=-2\Gamma(\xi+1)\sin(\pi\xi/2)/\pi\ne0 .
\]
If \(\xi\) is even, the Fourier series is finite.

For the exponential family use \(\widehat f(\omega)=\int_{\mathbb R}f(x)e^{-i\omega x}\,dx\). For \(\xi\) not even,
\[
\widehat f(\omega)\sim b_\xi|\omega|^{-q},\qquad
b_\xi=2\Gamma(\xi+1)\sin(\pi\xi/2)\ne0 .
\tag{2}
\]
For completeness, let \(\chi\) be a smooth even compactly supported cutoff equal to one near zero. Subtract \(\chi(x)(1-|x|^\xi)\) from \(f(x)\). On the positive half-line the remainder and its derivatives of order \(k\) are \(O(x^{2\xi-k})\) near zero, as follows by differentiating the expansion of the exponential. All derivatives are integrable away from zero. For any such remainder with exponent \(\eta>0\), split the Fourier integral at \(1/|\omega|\) and integrate by parts \(k>\eta+1\) times above the split. The integral below the split, the boundary terms and the integral after integration by parts are each \(O(|\omega|^{-\eta-1})\). Apply this on both half-lines with \(\eta=2\xi\). Likewise, \(|x|^\xi(\chi(x)-e^{-|x|})\) gives a remainder with exponent \(\xi+1\). The exact transform of \(|x|^\xi e^{-|x|}\) is \(2\Gamma(\xi+1)\operatorname{Re}(1+i\omega)^{-\xi-1}\), whose leading term is \(-b_\xi|\omega|^{-q}\). The minus sign in the cusp of \(f\) gives (2). If \(\xi\) is even, \(f\) is Schwartz.

## Off-center bands

Partition the frequency line into bands of width \(\Omega_n\) centered at \(k\Omega_n\), \(k\in\mathbb Z\). In a band with \(k\ne0\) use the offset \(u=\omega-k\Omega_n\). Periodicity and the bound from the central band give \(m(s\sqrt{t/n}\,\omega)^n\le e^{-c' t u^2}\), with uniform convergence to \(e^{-tu^2}\) for bounded \(u\). Also \(|\omega|\ge |k|\Omega_n/2\), and the two tail formulas above imply bounds by a constant times \(\Omega_n^{-q}|k|^{-q}\) for the data coefficients or transforms. On \(|u|\le R\) for any fixed \(R\), the coefficient or transform times \(\Omega_n^q|k|^q\) tends to its tail constant uniformly in \(k\ne0\), since \(|\omega|/(|k|\Omega_n)\to1\) there. On \(|u|>R\), the shifted Gaussian sums over \(2\mathbb Z\), or integrals over \(\mathbb R\), have tails tending uniformly to zero. These estimates and \(\sum_{k\ne0}|k|^{-q}<\infty\) justify the replacement by the Gaussian profiles with error \(o(\Omega_n^{-q})\), uniformly in \(x\). They also justify extending each Gaussian from its band to all frequencies. The exact heat term outside the central band is exponentially small in \(n\).

For the periodic case this proves the uniform expansion
\[
C(t/n)^nf(x)-H_tf(x)
=n^{-p}L_{C,f}(x)
 +c_\xi\Omega_n^{-q}
   \sum_{k\ne0}|k|^{-q}\sum_{j\in\mathbb Z}
      e^{-t(2j-k\Omega_n)^2}e^{2ijx}
 +o(n^{-p}+\Omega_n^{-q}).
\tag{3}
\]
For the exponential case, write \(h_t(x)=e^{-x^2/(4t)}/\sqrt{4\pi t}\). Integrating the shifted Gaussian with the inverse transform convention \(d\omega/(2\pi)\) replaces the double sum in (3) by
\[
h_t(x)\sum_{k\ne0}|k|^{-q} e^{ik\Omega_n x},
\]
and replaces \(c_\xi\) by \(b_\xi\).

## Sharpness and oscillation

If \(q/2<p\), the central term is lower order. All Fourier weights in the periodic alias profile are positive, so its supremum is attained at \(x=0\). In the exponential case the triangle inequality and \(h_t(x)\le h_t(0)\) again give the supremum at \(x=0\). Therefore in this regime
\[
\begin{aligned}
\Omega_n^q d_n(C,|\sin|^\xi)
 &= |c_\xi|\sum_{k\ne0}|k|^{-q}\Theta_t(k\Omega_n)+o(1),\\
\Omega_n^q d_n(C,e^{-|\cdot|^\xi})
 &= 2|b_\xi|h_t(0)\zeta(q)+o(1),
\end{aligned}
\]
where \(\Theta_t(z)=\sum_{j\in\mathbb Z}e^{-t(2j-z)^2}\). Each coefficient is positive and the periodic profile is uniformly bounded below because every shifted lattice has a point at distance at most one. The Fourier series of \(\Theta_t\) has strictly positive coefficients, obtained by integrating each Gaussian over a period and summing the translates. In particular \(\Theta_t(z)<\Theta_t(0)\) if \(z\) is not a multiple of 2, and the same strict inequality holds for the full periodic profile by its \(k=1\) term. Because \(\Omega_n\) increases to infinity with increments tending to zero, every residue modulo 2 is approached along a subsequence. Thus the periodic normalized error has distinct accumulation values.

If \(q/2\ge p\), (3) and its real-line analogue give the upper bound \(O(n^{-p})\). In the periodic case, any fixed nonzero frequency with \(a_j\ne0\) gives the matching lower bound by (1), because the supremum norm dominates the magnitude of that Fourier coefficient. In the real-line case, convolve the error with a fixed Schwartz function \(\varphi\) whose transform is smooth and compactly supported in a nonzero-frequency interval with \(\widehat f\ne0\). Such an interval exists since \(\widehat f(0)>0\). Equation (1) and dominated convergence give a nonzero uniform limit for the convolved error multiplied by \(n^p\). The inequality \(\|E*\varphi\|_\infty\le\|E\|_\infty\|\varphi\|_1\) yields the matching lower bound. This argument includes the crossover \(q/2=p\). Even exponents follow directly from finite Fourier support or the Schwartz calculation.

The exact script verifies the Taylor coefficients for both schemes and the cusp Fourier recurrence for the elementary exponent \(\xi=1\). The proof of the uniform rate does not use fitted slopes or numerical quadrature.
