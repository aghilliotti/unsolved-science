# A convergent density formula for the Riesz equilibrium measure of an annulus

Let $d\ge1$, $0<r<R<\infty$, and $d-2<s<d$. On the closed annulus $A=\{x\in\mathbb R^d:r\le |x|\le R\}$, the Riesz equilibrium probability measure has an explicit positive series of radial densities, with a geometric remainder in total variation. This answers Edward Saff's annulus problem in the Sofia workshop collection. For $d=1$ the annulus is the union of two intervals. The usual logarithmic convention applies at $s=0$. [Kryvonos, ed., arXiv:2312.07754v1, p. 9](https://arxiv.org/pdf/2312.07754v1#page=9)

## The formula

Put $\alpha=d-s\in(0,2)$ and $\beta=\alpha/2$. Use the source's kernel $K_s(t)=t^{-s}/s$ for $s\ne0$, with $K_0(t)=-\log t$. Write measures on radii as functions of the radius times $dv$, with the uniform angular distribution understood. Set
$$
w_R(v)=\frac{2v^{d-1}}{R^{d-2\beta}B(d/2,1-\beta)(R^2-v^2)^\beta},
\quad 0<v<R.
$$
This is the radial density of the ball equilibrium probability $\omega_R$. In particular
$$
q=\int_0^r w_R(v)\,dv=I_{r^2/R^2}(d/2,1-\beta)\in(0,1).
$$
Here $B$ is the beta function and $I$ the regularized incomplete beta function. In dimensions at least two the classical ball formula includes the constant-potential property at every point of the closed ball. The one-dimensional property follows below from the entrance kernel and continuation in the exponent. [Chafaï–Saff–Womersley, Theorem 1.1 and Appendix D.2](https://arxiv.org/abs/2108.00534)

Use the radial kernels
$$
E(u,t)=\frac{2\sin(\pi\beta)}{\pi}\,
       \frac{(r^2-u^2)^\beta\,t}{(t^2-r^2)^\beta(t^2-u^2)}
       \quad(0\le u<r<t),
$$
$$
Q^0(t,v)=\frac{2\sin(\pi\beta)}{\pi}\,
       \frac{(t^2-R^2)^\beta\,t^{2-d}v^{d-1}}
            {(R^2-v^2)^\beta(t^2-v^2)}
       \quad(t>R,\ 0<v<R).
$$
For $d=1$ and $1<\alpha<2$, define the adjusted return kernel by
$$
Q(t,v)=Q^0(t,v)-\left(\int_0^R Q^0(t,a)\,da-1\right) w_R(v).
$$
In all other cases set $Q=Q^0$. The exit kernel $E(u,\cdot)$ is a probability density and the return kernel $Q(t,\cdot)$ is a subprobability density. The adjustment makes it a probability density in the one-dimensional recurrent regime. These are the classical stable ball exit and entrance laws. In dimension one, the correction in Kyprianou–Pardo–Watson's Theorem 1.1 is proportional to $(R^2-v^2)^{-\beta}$ before radial averaging. Since the entrance mass is one by recurrence, it has exactly the displayed coefficient after averaging. The angular simplification for both kernels uses the elementary ordinary ball Poisson identity $\int_{\mathbb S^{d-1}} |t\theta-ue_1|^{-d}d\sigma(\theta)=t^{2-d}/(t^2-u^2)$ for $t>u$, with normalized angular measure. For $d=1$ it follows by averaging the two reciprocal distances. [Blumenthal–Getoor–Ray](https://doi.org/10.1090/S0002-9947-1961-0126885-4), [Kyprianou–Pardo–Watson, Theorem 1.1](https://arxiv.org/abs/1112.3690)

Define $h_0(u)=w_R(u)$ on $(0,r)$. For $n\ge0$, compute
$$
e_n(t)=\int_0^r E(u,t)h_n(u)\,du,\qquad t>r,
$$
$$
b_n(v)=\int_R^\infty Q(t,v)e_n(t)\,dt,\qquad 0<v<R,\qquad
h_{n+1}(u)=b_n(u)\quad(0<u<r).
$$
Then the annulus equilibrium radial density is
$$
\boxed{
\frac{1}{Z}\left[w_R(v)+\sum_{n=0}^\infty\{e_n(v)+b_n(v)\}\right]
\ \mathbf 1_{\{r<v<R\}},
}
$$
where $Z$ is the integral of the expression before dividing by $Z$. This involves only positive one-dimensional quadratures. In the adjusted return kernel, the already combined $Q$ is nonnegative. The corresponding Lebesgue density at $x$, for $r<|x|<R$, is the displayed radial density divided by $|\mathbb S^{d-1}||x|^{d-1}$. There is no mass on either sphere. Retaining only $n=0,\ldots,N-1$ in the sum and normalizing gives a probability $\mu_N$ with
$$
\|\mu_N-\mu\|_{\rm TV} \le \frac{2q^{N+1}}{1-q},
$$
where $\|\cdot\|_{\rm TV}$ denotes total variation mass. One can replace $q^{N+1}$ in this estimate by the computed remaining hole mass.

## Contraction and normalization

For fixed $t>R$, the ratio $Q(t,v)/w_R(v)$ is nonnegative and increasing in $v\in(0,R)$. For $Q^0$ this follows from its sole $v$-dependent factor $(t^2-v^2)^{-1}$ after division. The recurrent adjustment subtracts a constant from the ratio. The average of an increasing function over $(0,r)$ with weight $w_R$ is bounded by its average over $(0,R)$. Therefore
$$
\int_0^r Q(t,v)\,dv\le q\int_0^R Q(t,v)\,dv\le q.
$$
The same monotonicity gives the pointwise bound $Q(t,v)\le w_R(v)/(1-q)$ for $v<r$, by integrating the ratio over $(r,R)$.

Let $\rho_n$ be the hole measure with radial density $h_n$, let $\nu_N$ be the unnormalized annulus measure keeping only the first $N$ increments, and write $m_n=\rho_n(\mathbb R^d)$. The construction uses $E$ to move the hole mass to the complement of the inner ball, and retains in the annulus everything that lands there. Only the overshoot beyond $R$ is moved by $Q$, with any return to the hole used in the next step. Since $E$ has mass one and $Q$ is substochastic, the total mass of the increment plus $m_{n+1}$ is at most $m_n$. The bounds just proved give
$$
m_{n+1}\le q m_n,\qquad
\rho_{n+1}\le\frac{m_n}{1-q}\,\omega_R\big|_{\{|x|<r\}}.
$$
Thus $m_N\le q^{N+1}$. Summing the mass inequalities proves that $\nu_N\uparrow\nu$ with $1-q\le Z=\nu(A)\le1$, and $\|\nu-\nu_N\|_{\rm TV}\le m_N$. Dividing $\nu_N$ and $\nu$ by their respective masses gives the stated bound by the triangle inequality.

## Preservation of potentials

If $s>0$, each elementary sweep preserves the Riesz potential at every point on the target of the sweep, including its spherical boundary. For completeness, take $0<\alpha<d$. The potential kernel of the symmetric $\alpha$-stable process is a positive multiple of $|x-y|^{\alpha-d}$. The strong Markov property decomposes this kernel at the first exit from the hole or first entrance to the outer ball, as the killed occupation density plus the integrated full potential of the hitting distribution. The killed occupation term vanishes in the strict target. The hitting kernels are absolutely continuous. Their potentials are continuous on the strict target because the densities there are locally bounded. This gives equality there by continuity, and the equality extends across the boundary for a fixed pole in the strict source by the following estimate. Near a point of the target sphere the hitting density is bounded by a constant times distance to the sphere to the power $-\beta$. To see continuity there, its integral against $|z-y|^{\alpha-d}$ on a ball of radius $\epsilon$ is $O(\epsilon^{\alpha-\beta})$ uniformly for $y$ near that sphere. For example, each dyadic ball of radius $\ell$ contributes $O(\ell^{\alpha-\beta})$ using the bound $O(\ell^{d-\beta})$ on the weighted volume of a ball with that radius. The latter follows by flattening the sphere and integrating $t^{-\beta}$ in the normal direction. The part away from the point is continuous by domination. This also establishes the ball-potential equality on the boundary for the density $w_R$. [Blumenthal–Getoor–Ray](https://doi.org/10.1090/S0002-9947-1961-0126885-4), [Chafaï–Saff–Womersley, Appendix D.2](https://arxiv.org/abs/2108.00534)

In dimension one and $0<\alpha<1$, the same pointwise entrance identity also gives the interval ball formula directly. For an exterior pole $t>R$, multiply that identity by $t^{1-\alpha}$ and let $t\to\infty$. The scaled one-dimensional bare entrance density tends to a positive constant times $(R^2-v^2)^{-\beta}$, and is dominated by a multiple of this radial power for $t\ge2R$. For the unnormalized kernel $|x-y|^{\alpha-1}$, the scaled point potential tends to one. Thus $w_R$ has constant potential on the closed interval. The same analyticity argument as in the next paragraph, applied directly to the two-point potential difference for $w_R$, extends this property to $0<\alpha<2$ with the logarithmic convention at $\alpha=1$. The beta normalization is analytic on a complex neighborhood of each such real exponent.

For $d=1$ and $\alpha\ge1$, it suffices that sweeps preserve the difference of potentials at any two target points. For fixed strict source point and any two target points $y,y'$, the bare kernel identities with integrand
$$
\frac{|y-z|^{\alpha-1}-|y'-z|^{\alpha-1}}{1-\alpha}
$$
continue analytically from $0<\alpha<1$ to $0<\alpha<2$, with the removable value $-\log|y-z|+\log|y'-z|$ at $\alpha=1$. These identities use the unaveraged exit and bare entrance laws, or their symmetric averages when the sources are radial. On each compact subinterval of exponents, the singularities at a target endpoint are locally integrable with a bound of order $|z-y|^{\alpha/2-1}$ when the kernel is singular there. More precisely, on a sufficiently small complex neighborhood of any given real exponent the real parts give an integrable fixed power bound at the endpoint, and the logarithmic factors from differentiation remain integrable. At an interior target point only the power $|z-y|^{\alpha-1}$ can be singular. At infinity the exit density decays as $|z|^{-1-\alpha}$ and the kernel difference is $O(|z|^{\alpha-2})$, so the same domination works there. The recurrence correction changes the potential by a multiple of $U^{\omega_R}$, constant on the whole closed outer interval. This proves the required difference identities for the actual entrance kernel as well. The individual integrals for the fixed source points are finite. [Blumenthal–Getoor–Ray](https://doi.org/10.1090/S0002-9947-1961-0126885-4), [Kyprianou–Pardo–Watson, Theorem 1.1](https://arxiv.org/abs/1112.3690)

## Identification of the equilibrium measure

For $s>0$, apply the potential identities to the two sweeps at each iteration. They give $U^{\nu_N}+U^{\rho_N}=U^{\omega_R}$ everywhere on $A$. The hole domination bounds $U^{\rho_N}$ uniformly there by $m_{N-1}U^{\omega_R}/(1-q)$ for $N\ge1$. Monotone convergence then gives $U^\nu=U^{\omega_R}$ on all of $A$.

For $s<0$, the kernel is bounded on pairs of points in the closed outer ball. Using the continued identities on potential differences gives constant $U^\nu$ on $A$ by total-variation convergence of $\nu_N$ and vanishing mass of $\rho_N$. All integrations of differences are justified directly, since the difference kernel is bounded even for an evaluation against an overshoot outside $R$.

For $s=0$ (only needed in $d=1$), replace $K_0(t)$ by the shifted kernel $\log(2R/t)$, nonnegative on pairs of points in the outer ball. The difference identity applies at every finite step. To justify integrating the intermediate measures, the exit densities are uniformly bounded near the outer radius, due to its positive distance from the hole. Near the inner radius their integrated potential is finite by the pointwise exit identity and local boundedness of the incoming hole density. In more detail, $h_0$ is bounded on the hole, and every later $h_n$ is bounded there by the domination above. For $t$ just above $r$, the integral in $u$ defining $e_n(t)$ is bounded by $C_n(t-r)^{-\beta}$ using $(r^2-u^2)^\beta/(t^2-u^2)\le(r^2-u^2)^{\beta-1}$ and integrability over $(0,r)$. The return density is bounded by a constant times $(R-v)^{-\beta}$ because $e_n$ is bounded near $R$ and, in $d=1$, $\alpha=1$, the near-$R$ integrand in $t$ can be bounded by a constant times $(t-R)^{\beta-1}(R-v)^{-\beta}$. At infinity the exit tail is $O(t^{-1-\alpha})$, and return probability is at most one. Therefore the power bounds allow all logarithmic integrals locally, including both endpoints, and the tail also has finite log moment.

Fix $y_0$ in the strict annulus. On any compact radial neighborhood of $|y_0|$ inside $(r,R)$, the $e_n$ density is uniformly bounded by a constant times $m_n$ using a positive gap to the hole. On the same neighborhood, the monotone ratio bound for $Q(t,\cdot)/w_R$ gives a uniform bound by the reciprocal of the $w_R$ mass strictly above that neighborhood. Thus the increments of $\nu_N$ have summable density bounds near $y_0$ and $U^\nu(y_0)<\infty$. The shifted-kernel potential of $\rho_N$ tends uniformly to zero on $A$ by domination by
$m_{N-1}\omega_R/(1-q)$ and the bounded constant potential of $\omega_R$. The difference identities and monotone convergence now give constant finite $U^\nu$ on the closed annulus, including its endpoints.

In each case $\mu=\nu/Z$ is a probability on $A$ with finite constant potential everywhere on $A$. The variational criterion for equilibrium applies. Equivalently, subtracting the energy of $\mu$ from that of any finite-energy probability $\eta$ on $A$ leaves the energy of the mass-zero signed measure $\eta-\mu$, since the constant-potential cross term vanishes. This energy is nonnegative with equality only at zero for these kernels. For $s>0$ this is strict positive definiteness of the Riesz kernel, and the mass-zero form for the log and negative exponents follows from their standard Fourier energy representation. Thus $\mu$ is the unique equilibrium probability. [Chafaï–Saff–Womersley, §1 and Appendix A](https://arxiv.org/abs/2108.00534)

## Prior work

The ball equilibrium and individual stable ball kernels are classical inputs. Iterated balayage also has precedents in weighted problems, including weighted two-interval supports. The two specific ball kernels, their radial ordering and a quantitative return bound give the density series here for the unweighted concentric annulus. Dragnev and collaborators distinguish the unweighted Coulomb shell, where the equilibrium is on the outside sphere, from the strictly subharmonic range here. Their 2026 paper describes the strictly subharmonic unweighted density as unknown and gives explicit results for a different problem with an external field. Clements and Love's planar electrostatic ring is the special three-dimensional Coulomb interaction restricted to a plane, corresponding to $d=2,s=1$ in this notation. Love also obtained iterated series for the capacity in this special case. [Dragnev–Orive–Saff–Wielonsky](https://doi.org/10.1007/s00365-025-09721-8), [Coulomb equilibrium in an attractive–repellent field, p. 2](https://arxiv.org/abs/2601.17337), [Clements–Love](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/potential-problems-involving-an-annulus/42342DAC96E2460A27C80EA8CF288518), [Love's capacity series](https://www.cambridge.org/core/journals/proceedings-of-the-royal-society-of-edinburgh-section-a-mathematics/article/abs/20inequalities-for-the-capacity-of-an-electrified-conducting-annular-disc/F6A0E089ED36C106F88A9C5FED3A3C62)


## Check in the classical logarithmic case

If $d=1$ and $s=0$, averaging the potential of the two points $\pm v$ gives $-\tfrac12\log|x^2-v^2|$. The pushforward under $x\mapsto x^2$ of the annulus equilibrium measure is therefore the ordinary arcsine equilibrium measure on $[r^2,R^2]$. Its pullback has radial density $2v/(\pi\sqrt{(v^2-r^2)(R^2-v^2)})$ and second moment $(r^2+R^2)/2$. This is an independent classical specialization of the series.

## Formal verification scope

The pinned Lean file proves the monotonicity of the radial return ratio, the return-to-hole mass bound for a measurable weighted cut, the geometric remaining mass bound, the emitted-tail mass bound, and the total variation estimate after normalization. The derivation of the stable kernels and the equilibrium identification by potential preservation are in this manuscript.
