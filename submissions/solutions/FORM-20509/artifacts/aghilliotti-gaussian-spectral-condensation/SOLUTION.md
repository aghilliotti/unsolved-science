# Gaussian truncation spectra fill the nonnegative axis

Melnikov's §5 asks whether the discrete spectra of the restricted collision operators with truncated Gaussian equilibrium condense into continuous spectrum as the truncation radius tends to infinity. The operator acts on the Gaussian-weighted Hilbert space specified in §2 and used for the discrete approximation in §4. We show that its limit has spectrum and essential spectrum both equal to \([0,\infty)\). Every positive interval contains arbitrarily many eigenvalues of every sufficiently large truncation, counted with multiplicity, and the limit has absolutely continuous spectrum whose support is all of \([0,\infty)\). A Mourre estimate excludes singular continuous spectrum and gives only finitely many eigenvalues on every bounded interval separated from zero. [Y. B. Melnikov, §4–5, pp. 241–248.](https://doi.org/10.1155/S1026022604401022)

## Collision operator and natural limit

Write \(\phi(x)=\pi^{-1/2}e^{-x^2}\), \(h(x)=\sqrt{\phi(x)}\), and \(I_a=[-a,a]\). Under the unitary change from \(L^2(dx/\phi)\) to \(L^2(dx)\), \(u=hv\), the collision operator becomes
\[
 L v(x)=\int_{\mathbb R}\frac{\phi(y)v(x)-h(x)h(y)v(y)}{|x-y|}\,dy .
\]
We use the nonnegative closed quadratic form
\[
 \mathcal E(v)=\tfrac12\int_{\mathbb R^2}
       \frac{|h(y)v(x)-h(x)v(y)|^2}{|x-y|}\,dx\,dy.
\]
Its domain consists of the \(L^2\) functions for which the integral is finite. The linear map in the integrand, from \(L^2(\mathbb R)\) to \(L^2(\mathbb R^2)\) after division by \(\sqrt{2|x-y|}\), is closed. Indeed, convergence of a pair in both \(L^2\) spaces yields a common subsequence with almost-everywhere convergence in both spaces. Almost-everywhere convergence of \(v_j\) on \(\mathbb R\) implies convergence at both coordinates for almost every pair \((x,y)\). The domain is dense because it contains \(C_c^\infty(\mathbb R)\), using the differentiability of \(h,v\) near the diagonal and the square integrability of \(h\) and \(v\) away from it. The first representation theorem therefore defines a selfadjoint nonnegative \(L\).

The forms \(\mathcal E_a\) obtained by integrating on \(I_a^2\) are closed on \(L^2(\mathbb R)\) by the same argument. Their associated operators are the unnormalized restrictions on \(I_a\), extended by zero on the orthogonal complement. The forms increase to \(\mathcal E\), including their domains in the sense of the monotone form theorem. Monotone convergence for closed forms gives strong resolvent convergence along integer radii. The resolvents at \(-1\) for intermediate radii lie between these consecutive integer resolvents in the quadratic-form order, so the same convergence holds for all radii. The restriction with the source's probability normalization divides the operator by \(Z_a=\int_{I_a}\phi\to1\). This scalar change preserves strong resolvent convergence, by the uniform resolvent estimate for nonnegative selfadjoint operators at \(-1\). The embedded operators converge to \(L\), and the discrete spectra discussed below are those on \(L^2(I_a)\) itself.

For smooth compactly supported \(v\) an exact split of the displayed kernel is
\[
 L v=h A_0(hv)+V v-Kv,\qquad
 A_0 w(x)=\int_{|t|\le1}\frac{w(x)-w(x+t)}{|t|}\,dt,
\]
where
\[
 V(x)=\int_{|t|\le1}\frac{\phi(x+t)-\phi(x)}{|t|}\,dt+
       \int_{|t|>1}\frac{\phi(x+t)}{|t|}\,dt,\qquad
 K(x,y)=\frac{\mathbf1_{\{|x-y|>1\}}\,h(x)h(y)}{|x-y|}.
\]
In this formula \(V\) is bounded and tends to zero at either infinity. For the first integral use the supremum of \(|\phi'|\) on \([x-1,x+1]\). For the second, write \(y=x+t\), dominate by \(\phi(y)\), and send \(|x|\) to infinity. The integral operator \(K\) is Hilbert–Schmidt because \(\iint |K(x,y)|^2\,dx\,dy\le\|\phi\|_1^2\).

For justification of the operator identity, first truncate away from \(|x-y|=0\). The resulting bounded symmetric operator represents the corresponding bounded quadratic form by expanding the square. For a smooth compactly supported \(v\), \(A_0(hv)\) converges in \(L^2\) as the inner cut-off tends to zero, by the translation estimate below, and the small-distance multiplication term converges uniformly. Pair the truncated identity with an arbitrary element of the form domain. Cauchy–Schwarz in the form integral permits passage to the limit and identifies \(v\) as belonging to the operator domain with the stated \(Lv\). The same reasoning works on \(I_a\) for packets with support at distance greater than one from its endpoints.

## Escaping approximate eigenvectors at every energy

Let
\[
 m(N)=2\int_0^1(1-\cos Nt)\,\frac{dt}{t}.
\]
Then \(m(0)=0\), \(m\) is continuous, and \(m(N)\to\infty\) as \(N\to\infty\). For the last fact, substitute \(s=Nt\) and integrate over the disjoint intervals \(2k\pi+[\pi/2,3\pi/2]\) on which \(1-\cos s\ge1\), giving a divergent harmonic lower bound. In particular every nonnegative number occurs as some \(m(N)\).

The following estimate is uniform in the carrier frequency \(N\). If \(w_N(x)=e^{iNx}w(x)\) and \(w\) is smooth and compactly supported, then
\[
 e^{-iNx}(A_0-m(N))w_N(x)
   =\int_{|t|\le1} e^{iNt}\frac{w(x)-w(x+t)}{|t|}\,dt,
 \qquad
 \|(A_0-m(N))w_N\|_2\le 2\|w'\|_2.
\]
In fact the odd sine term integrates to zero, and translation invariance and the fundamental theorem of calculus give
\(\|w(\cdot+t)-w\|_2\le |t|\|w'\|_2\). Integrating this estimate in \(t\) gives the bound.

Fix \(\lambda\ge0\). Let \(\chi\) be a smooth function supported in \([-1,1]\) of \(L^2\)-norm one. For \(R\to\infty\), set \(\delta_R=R^{-2}\), \(\chi_R(x)=\delta_R^{-1/2}\chi((x-R)/\delta_R)\), and choose \(N_R\) so that \(\phi(R)m(N_R)=\lambda\). Define \(v_R(x)=e^{iN_Rx}\chi_R(x)\). These are unit vectors with compact support escaping to infinity, so \(v_R\rightharpoonup0\).

For \(x\) in their support,
\[
 |x^2-R^2|\le 2R\delta_R+\delta_R^2=\eta_R,\qquad
 |\phi(x)/\phi(R)-1|\le e^{\eta_R}-1.
\]
Because \(h'=-xh\) and \(\|\chi_R'\|_2=\delta_R^{-1}\|\chi'\|_2\),
\[
 \|(h\chi_R)'\|_2
 \le h(R)e^{\eta_R/2}
       (R+\delta_R+\delta_R^{-1}\|\chi'\|_2)\longrightarrow0.
\]
The modulation estimate for \(w=h\chi_R\) now yields
\[
 \|(L-\lambda)v_R\|_2
 \le 2\|h\|_\infty\|(h\chi_R)'\|_2+
      \lambda(e^{\eta_R}-1)+\|Vv_R\|_2+\|Kv_R\|_2
 \longrightarrow0.
\]
Here the last two terms use respectively decay of \(V\) and compactness of \(K\). This is a singular Weyl sequence for every \(\lambda\ge0\). Nonnegativity and Weyl's criterion give
\(\sigma(L)=\sigma_{\rm ess}(L)=[0,\infty)\). A selfadjoint operator has no residual spectrum, and separability allows at most countably many distinct eigenvalues. Consequently all other points of \([0,\infty)\) belong to its continuous spectrum. At zero, \(h\) is a stationary eigenvector with \(\mathcal E(h)=0\).

## Accumulation of discrete eigenvalues

For each radius \(a>0\), the Gaussian is smooth and bounded away from zero on the finite interval \(I_a\). Melnikov's Theorem 3.4 therefore gives discrete spectrum for \(L_a\), the normalized restricted operator. For a packet supported at distance greater than one from the endpoints, comparison of the full and restricted formulas gives, on \(I_a\),
\[
 L_a v_R=Z_a^{-1}P_a L v_R-
 Z_a^{-1}\left(\int_{|y|>a}\frac{\phi(y)}{|x-y|}\,dy\right)v_R(x),
\]
where \(P_a\) is restriction. For fixed \(R\), the last multiplier on the packet is bounded by \(\int_{|y|>a}\phi\) and goes to zero as \(a\to\infty\). Thus for every \(\lambda\ge0\) and \(\varepsilon>0\), first choosing \(R\) with arbitrarily small residual for \(L-\lambda\) and then taking all sufficiently large \(a\) gives
\(\operatorname{dist}(\lambda,\sigma(L_a))<\varepsilon\). This conclusion uses the selfadjoint spectral theorem on a unit vector.

More precisely, fix \(\lambda>0\), a radius \(\varepsilon\in(0,\lambda)\), and an integer \(k\ge1\). Take \(k\) packets with disjoint supports and individual residuals below \(\varepsilon/(4\sqrt{k})\), and then take \(a\) sufficiently large so that their truncated residuals are below \(\varepsilon/(2\sqrt{k})\). For every unit vector in their \(k\)-dimensional span, Cauchy–Schwarz bounds the truncated residual by \(\varepsilon/2\). If the spectral projection on \((\lambda-\varepsilon,\lambda+\varepsilon)\) had rank less than \(k\), its kernel would contain a unit vector in that span, whose residual is at least \(\varepsilon\), by the spectral theorem. Thus the number of discrete eigenvalues in the interval tends to infinity. The same argument works for an interval \([0,\varepsilon)\) about zero by nonnegativity.

## The absolutely continuous spectral component

The kernel argument above also gives enough regularity to prove a Mourre estimate for the Gaussian realization. In particular, the dense continuous set obtained from Weyl sequences is accompanied by a genuinely absolutely continuous spectral component.

Choose an even smooth cutoff \(0\le \rho\le1\), equal to one for \(|t|\le1\) and zero for \(|t|\ge2\). Replace \(A_0\) by
\[
 A f(x)=\int_{\mathbb R}\frac{\rho(t)}{|t|}(f(x)-f(x+t))\,dt.
\]
In the previous decomposition, replace \(\mathbf 1_{\{|t|\le 1\}}\) by \(\rho(t)\) throughout. Denote the resulting multiplier and integral operator by \(V\) and \(K\). Then \(V,V',V''\) are bounded, continuous, and tend to zero at infinity. The claims for their derivatives follow from the same dominated-convergence proof as for \(V\), with \(\phi\) replaced by its derivatives, using \(\phi',\phi'',\phi'''\) for the near-diagonal estimates. The kernel of \(K\) is smooth because \(1-\rho\) vanishes near the diagonal.

By Fourier transformation \(A\) is the nonnegative multiplier with symbol \(m_\rho(N)=2\int_0^\infty\rho(t)(1-\cos(Nt))\,dt/t\). This symbol tends to infinity with \(|N|\) by the same harmonic lower bound, and is bounded by \(C(1+N^2)\). The form domain \(\mathcal Q\) for \(L\) coincides with the set of \(v\in L^2\) for which \(hv\) lies in the form domain \(\mathcal Q_0\) of \(A\). Indeed, delete \(|t|\le\epsilon\) in the integral formulas. The nonnegative forms for \(L\) increase to \(\mathcal E\), and those for \(A\) increase to its Fourier multiplier form, by monotone convergence and Plancherel. The multiplication and integral terms converge in operator norm, proving equality of forms and the domain assertion. A bounded Lipschitz function \(g\) multiplies \(\mathcal Q_0\) boundedly into itself. In the difference-form realization this follows from
\[
 |g(x)f(x)-g(y)f(y)|^2
 \le 2\|g\|_\infty^2 |f(x)-f(y)|^2+
     2\|g'\|_\infty^2|x-y|^2 |f(y)|^2
\]
and compact support of \(\rho\).

For a bounded function \(b\) tending to zero at infinity, \(M_b:\mathcal Q\to L^2\) is compact. For compactly supported \(b\) factor \(bv=(b/h)(hv)\). Frequencies \(|N|>M\) of \(hv\) have arbitrarily small \(L^2\)-norm on bounded subsets of \(\mathcal Q\) as \(M\to\infty\), since \(m_\rho(N)\to\infty\). Multiplication by \(b/h\) after the low-frequency projection is Hilbert–Schmidt, since \(b/h\) is bounded and has compact support and the Fourier projection onto \([-M,M]\) has a convolution kernel in \(L^2\). The general result follows by approximating in sup norm by compactly supported multipliers.

### Conjugation by a flow

Let \(F_s\) be the time-\(s\) flow of \(w(x)=x/(1+x^2)\) and \(\theta(x)=xw(x)\). The flow exists for all real times, is increasing, and preserves the two ends of the line. For \(s\) in any bounded interval its displacement is uniformly bounded, its derivative \(F_s'\) is bounded above and bounded away from zero, and its higher spatial derivatives and all mixed derivatives of positive total order needed below are bounded. The displacement follows from boundedness of \(w\), the derivative bounds from the flow variational equation and repeated differentiation with the bounded derivatives of \(w\). Let
\[
 U_s f(x)=\sqrt{F_s'(x)}f(F_s(x)).
\]
The change of variables verifies unitarity. Continuity on compactly supported smooth functions and density give a strongly continuous unitary group \(U_s=e^{isB}\) with selfadjoint generator \(B\).

Set \(k(t)=\rho(t)/|t|\) away from zero and
\[
 k_s(x,y)=\sqrt{F_s'(x)F_s'(y)}\,k(F_s(x)-F_s(y)).
\]
There is an exact form identity
\[
 U_s A U_s^*=A-2M_{\log F_s'}-T_s,\qquad
 T_s(x,y)=k_s(x,y)-k(x-y). \tag{1}
\]
Here \(T_s\) is a bounded operator, and the bounded correction on the right depends twice continuously differentiably on \(s\) in operator norm. To verify this, write \(t=y-x\) and \(a_s(x)=F_s'(x)\). Near the diagonal the smooth multiplicative factor
\[
 \frac{\sqrt{a_s(x)a_s(x+t)}}{\int_0^1 a_s(x+\tau t)\,d\tau}
\]
has value one and first derivative in \(t\) equal to zero at \(t=0\). Its numerator and denominator have the same linear term \(a_s'(x)t/2\). The factor minus one and its first three derivatives in \(s\) are \(O(t^2)\) uniformly for bounded \(s\). Thus the difference kernel and those derivatives are \(O(|t|)\) near the diagonal. Away from the diagonal they are uniformly bounded and have support where \(|t|\) is bounded. This proves the operator-norm assertions by the Schur test. The multiplication by \(\log F_s'\) has the same \(C^2\) regularity by the flow estimates.

For the diagonal term in (1), truncate \(A\) at \(|t|>\epsilon\), writing it as \(c_\epsilon I\) minus the integral with kernel \(k(x-y)\mathbf 1_{\{|x-y|>\epsilon\}}\). The conjugated cutoff is \(|F_s(x)-F_s(y)|>\epsilon\). Its two thresholds in \(y\) have displacements from \(x\) of magnitude \(\epsilon/a_s(x)+O(\epsilon^2)\), by Taylor's theorem and \(a_s\) bounded away from zero. For compactly supported smooth \(f\), replacing this cutoff by \(|x-y|>\epsilon\) changes the integral by
\[
 2 f(x)\log a_s(x)+O(\epsilon).
\]
This follows by integrating \(f(x)/|x-y|\) on the two small signed shells. The error is uniform and supported in a common compact set: \(k_s(x,y)f(y)=f(x)/|x-y|+O(1)\) there. The cutoff integral enters \(A\) with a negative sign, giving the sign in (1). Passage to \(L^2\) gives (1) on test functions. These functions are a form core for \(A\): mollification converges in the Fourier multiplier form norm by dominated convergence, maps \(L^2\) into \(H^1\), and compactly supported smooth functions approximate \(H^1\) in its norm, which dominates the form norm of \(A\). The flow maps the test functions bijectively to themselves. The bounded difference in (1), together with the core property on both sides, therefore extends the identity and shows \(U_s\mathcal Q_0=\mathcal Q_0\).

### Regularity and the estimate

Write \(h_s=h\circ F_s\), \(V_s=V\circ F_s\), and \(K_s=U_s K U_s^*\). The exact conjugated form is
\[
 L_s=U_s L U_s^*
    =M_{h_s} A M_{h_s}
      -2M_{h_s^2\log F_s'}-M_{h_s}T_sM_{h_s}+M_{V_s}-K_s. \tag{2}
\]
This form has the common domain \(\mathcal Q\). Indeed, \(h_s/h\) and its inverse are bounded Lipschitz multipliers on \(\mathcal Q_0\), because
\[
 h_s(x)/h(x)=\exp\!\left(-\int_0^s\theta(F_b(x))\,db\right)
\]
and \(\theta\) and its derivatives are bounded. This ratio is twice continuously differentiable in the bounded Lipschitz multiplier norm. The same flow estimates, with one extra derivative, bound the remainders in the difference quotients uniformly.

In (2) the first term is \(C^2\) in the operator norm of forms \(\mathcal Q\to\mathcal Q^*\). For the remaining terms, multiplication by \(h_s^2\log F_s'\) is \(C^2\) in sup norm, with spatially decaying first derivative in \(s\). The operator with kernel \(h_s(x)T_s(x,y)h_s(y)\) is \(C^2\) in Hilbert–Schmidt norm: the kernel and its first two \(s\)-derivatives are bounded by a constant times \(h(x)h(y)\), by the flow and cutoff estimates. \(K_s\) is also \(C^2\) in Hilbert–Schmidt norm. Its kernel is
\[
 \sqrt{F_s'(x)F_s'(y)}\,h_s(x)h_s(y)
 \frac{1-\rho(F_s(x)-F_s(y))}{|F_s(x)-F_s(y)|},
\]
whose fraction is a smooth function of the argument with its derivatives bounded. Bounds by a constant times \(h(x)h(y)\) then follow as above. Finally \(V_s\) is \(C^2\) in sup norm, with \(s\)-derivative at zero equal to the spatially decaying \(wV'\). Hence \((L_s+1)^{-1}\) is \(C^2\) in operator norm, by inversion of the coercive form isomorphism \(\mathcal Q\to\mathcal Q^*\) and composition with the continuous inclusions of \(L^2\). Since \((L_s+1)^{-1}=U_s(L+1)^{-1}U_s^*\), the resolvent identity \(R_z(s)=R_{-1}(s)[I-(z+1)R_{-1}(s)]^{-1}\) transfers the result to nonreal \(z=i\), proving \(L\in C^2(B)\) in the standard resolvent definition.

Differentiating (2) at zero uses \(\partial_s h_s|_0=-\theta h\). With \([L,iB]\) defined by the derivative of \(U_{-s} L U_{-s}^*\), it gives the form identity
\[
 [L,iB]=M_\theta L+L M_\theta+R, \tag{3}
\]
where \(R\) is a sum of Hilbert–Schmidt operators and bounded multiplication operators tending to zero spatially. This follows directly from the preceding regularity estimates, since changing \(M_h A M_h\) to \(L\) in each of the first two terms adds products with \(V\) or \(K\), also of these types.

For any bounded open interval \(J\) with positive infimum, let \(E_J\) be the \(L\)-spectral projection. It maps \(L^2\) boundedly into \(\mathcal Q\), and \(LE_J\) is bounded. Since \(\theta(x)\to1\) and all decaying multiplication operators are compact from \(\mathcal Q\) to \(L^2\), sandwiching (3) gives
\[
 E_J[L,iB]E_J=2E_J L E_J+C_J
 \ \ge\ 2\inf(J) E_J+C_J
\]
for a compact selfadjoint \(C_J\). In the anticommutator the terms with \(M_{\theta-1}\) are compact since \(E_JM_{\theta-1}\) and \(M_{\theta-1}E_J\) are compact. This is a Mourre estimate. The abstract theorem with resolvent \(C^2(B)\) regularity gives no singular continuous spectrum in \(J\), and finitely many eigenvalues in \(J\), counting multiplicity. [Duerinckx–Shirley, Appendix A, Theorem A.5.](https://mitia.duerinckx.web.ulb.be/publications-DS22.pdf)

Every nonempty open interval in \((0,\infty)\) contains a smaller interval with an infinite-dimensional spectral projection, because the essential spectrum is \([0,\infty)\). Removing finitely many eigenvectors leaves a nonzero absolutely continuous spectral projection on that smaller interval. Since these conclusions apply on every bounded positive interval, the absolutely continuous spectrum of \(L\), understood as the spectrum of its absolutely continuous part, is \([0,\infty)\). The singular continuous subspace is zero, since the remaining singleton \(\{0\}\) cannot carry an atomless spectral measure. Its zero eigenspace is one-dimensional: a zero of the nonnegative energy satisfies \(h(y)v(x)=h(x)v(y)\) for almost every \((x,y)\), so \(v/h\) is almost everywhere constant.

This also identifies what the truncation eigenspaces approach. Inside any nonempty positive open interval, choose a smaller interval \(J\) whose closure contains no eigenvalue of \(L\), using local finiteness. Its spectral projection for \(L\) is nonzero and entirely absolutely continuous. Strong resolvent convergence implies strong convergence of the spectral projections on \(J\), because neither endpoint is an eigenvalue. On the truncation side these projections span discrete eigenvectors and the zero extension off \(I_a\) makes no contribution on \(J\). Thus there are intervals at every positive energy scale where the discrete spectral projections converge to a nonzero, absolutely continuous spectral projection of the Gaussian limit.

## Prior scope

Melnikov and Yarevsky prove order-\(a^{-1}\) behavior for the first positive eigenvalues, and Melnikov's 2001 concentration theorem only locates an unbounded number of discrete levels near zero. §5 in 2004 explicitly leaves other parts of the limit spectrum open. Melnikov–Turuntaeva's 2020 chapter reprises the near-zero result in §3.4, Theorem 5, and in §7, PR1, explicitly leaves the case not uniformly separated from zero open, with the Gaussian as an example. Our result identifies the full absolutely continuous support of the weighted Gaussian limit and proves discrete spectral accumulation in every interval. [Melnikov–Turuntaeva, §§3.4 and 7.](https://doi.org/10.1007/978-3-030-31531-3_25)


## Lean verification

The written proof uses the spectral and quadratic-form theorems with their hypotheses verified above. The supplementary pinned Lean file checks the diagonal Jacobian cancellation, the oriented logarithmic shell integral, the Gaussian oscillation and polynomial envelope bounds, the Gaussian flow derivative, the uniform modulated kernel bound from the translation estimate, and the compact-operator algebra of the localized commutator.
