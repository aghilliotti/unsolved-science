# A rational pole plus a VMOA correction defeats the Hardy exponential test

In the concrete formulation of Problem 1, Aleman asks whether
$$
\sigma(T_g\mid H^2)=\{0\}\cup\{\lambda\ne0:e^{g/\lambda}\notin H^2\},
\qquad
T_g f(z)=\int_0^z f(\zeta)g'(\zeta)\,d\zeta
$$
for every $g\in\mathrm{BMOA}$. We give symbols for which the right-hand side misses every nonzero point of the spectral boundary. For any positive integer $M$, one symbol makes all of the first $M$ formal inverse iterates of the constant function $1$ belong to $H^2$ at every such boundary point, while the next iterate fails. [Aleman, Problem 1, p. 140](https://paperzz.com/doc/7120467/some-open-problems-on-a-class-of-integral)

## Relation to the earlier counterexample on Bergman spaces

The bare negative answer can already be derived from Aleman–Constantin's 2009 Theorem 5.2(ii) and Aleman–Peláez's 2012 Theorem C. Here is the connection. The 2009 construction has $g(a_j)=0$ at real points $a_j\uparrow1$ and $e^{g/\lambda}\in H^q$ for every $q>0$ and every $\lambda\ne0$. Its $g$ has bounded imaginary part, hence belongs to $\mathrm{BMOA}$. Along a subsequence the translated symbols $g\circ\varphi_{a_j}$ tend locally uniformly to $-\log(1-\xi z^2)$ with $|\xi|=1$, where $\varphi_a(z)=(a-z)/(1-az)$. These facts are from the construction in the proof of their theorem. [Aleman–Constantin, Theorem 5.2(ii), pp. 229–230](https://www.academia.edu/19095365/Spectra_of_integration_operators_on_weighted_bergman_spaces)

At $\lambda=2$ write $w=e^{\operatorname{Re}g}$ on the circle. Suppose $w\in A_\infty$, and choose $q>1$ with $w\in A_q$. For a centered arc $I_j$ of length comparable to $\delta_j=1-a_j$ about $1$, the average of $\log w$ on $I_j$ differs from its Poisson average at $a_j$ by a bounded amount. This follows by telescoping consecutive dyadic arc averages of the BMO function $\log w$ and summing the Poisson tail bounds. Since the Poisson average is $\operatorname{Re}g(a_j)=0$, the reverse Jensen inequality for $A_\infty$ gives $w(I_j)\lesssim\delta_j$. The $A_q$ estimate gives $w(2^\ell I_j)\lesssim\delta_j 2^{\ell q}$. For a fixed integer $D$ with $2D+2>q$, change variables by $\varphi_{a_j}$ in the boundary $H^2$ norm of $(1-z)^D e^{g(\varphi_{a_j}(z))/2}$. The Jacobian is at most $2\delta_j/|1-a_j z|^2$ and $|1-\varphi_{a_j}(z)|\le2\delta_j/|1-a_j z|$. The dyadic arc bound then gives a uniform norm bound by a constant times $\sum_{\ell\ge0}2^{-\ell(2D+2-q)}$. But the locally uniform limit $(1-z)^D(1-\xi z^2)^{-1/2}$ fails $H^2$ at a root of $1-\xi z^2$ distinct from $1$. This contradicts the uniform bound. Thus $w\notin A_\infty$ and Theorem C supplies $2\in\sigma(T_g\mid H^2)$ for the older symbol. [Aleman–Peláez, Theorem C](https://doi.org/10.1512/iumj.2012.61.4647) · [Restated as Limani–Malman, Theorem 1.1](https://arxiv.org/html/1905.03609)

Our contribution is an explicit counterexample within the rational-pole-plus-VMOA class that Aleman singled out as affirmative, an elementary nonsurjectivity witness for that family, and the exact finite inverse-iterate threshold at every point of the inherited spectral boundary.

## Choice of symbol and inherited spectrum

Use the principal logarithms
$$
u(z)=-\log(1-z),\qquad L(z)=1+u(z),\qquad
g_\beta(z)=u(z)-\beta\log L(z)\quad(\beta\in\mathbb R).
$$
On the disk $\operatorname{Re}(1-z)>0$ and $\operatorname{Re}L(z)>1-\log2>0$. Thus both logarithms are holomorphic, with bounded imaginary parts. In particular $u,g_\beta\in\mathrm{BMOA}$ by the bounded-conjugate characterization, and $g_\beta(0)=0$. The derivative
$$
(\log L)'(z)=\frac{u'(z)}{L(z)}
$$
also shows that $\log L\in\mathrm{VMOA}$. Indeed $|u'|^2(1-|z|^2)dA$ is a Carleson measure. On $|1-z|<\delta$ the factor $|L(z)|^{-2}$ is at most $(1+\log(1/\delta))^{-2}$. On the complement the derivative of $\log L$ is bounded uniformly for fixed $\delta$. A bounded derivative contributes $O(|I|^3)$ to the measure of a Carleson square over an arc $I$ of length $|I|$. Splitting the measure at $\delta$ and letting $\delta\downarrow0$ gives the vanishing Carleson condition.

Thus $T_{g_\beta-u}$ is compact. Such a Volterra operator has no eigenvalues by the scalar differential equation with the value at zero, so this compact operator is quasinilpotent. Limani–Malman's spectral stability theorem gives $\sigma(T_{g_\beta})=\sigma(T_u)$. For $s=1/\lambda$ the boundary weight of $e^{su}$ is comparable to $|t|^{-2\operatorname{Re}s}$ on arcs near $1$, and smooth and positive elsewhere. This weight is in $A_\infty$ precisely for $\operatorname{Re}s<1/2$. For the forward regime one may choose $p>1$ with $-1<-2\operatorname{Re}s<p-1$ so the power weight is in $A_p$. In the other regime it is not even integrable. Also $e^{su}\in H^2$ precisely for $\operatorname{Re}s<1/2$ by the radial argument below with $\beta=d=0$. Aleman–Peláez's Theorem C thus gives
$$
\sigma(T_{g_\beta})=\{\lambda:|\lambda-1|\le1\}.
$$
[Limani–Malman, Theorems 1.1 and 2.1](https://arxiv.org/html/1905.03609) · [Aleman–Peláez, Theorem C](https://doi.org/10.1512/iumj.2012.61.4647)

These symbols have $g_\beta'=r+h'$ with $r(z)=1/(1-z)$ and $h=-\beta\log L\in\mathrm{VMOA}$. Thus the example also corrects the affirmative remark about that class immediately following the question. The cited Young paper studies the normalized Cesàro operator $(1/z)\int_0^z$ and describes rational-symbol spectra and Calkin-algebra relations in its abstract. The counterexample below uses exactly the unnormalized $T_g$ in Problem 1. [Aleman, p. 140](https://paperzz.com/doc/7120467/some-open-problems-on-a-class-of-integral) · [Young, Integral Equations and Operator Theory 50 (2004), 129–146](https://doi.org/10.1007/s00020-003-1286-0)

## Exact Hardy-space threshold

Write $W(z)=e^{s g_\beta(z)}$ for $s=1/\lambda\ne0$, and let $P$ be a nonzero polynomial with complex coefficients and degree $d$. Near $z=1$ put $v=|1-z|$. The imaginary parts of $u$ and $\log L$ are bounded and $\operatorname{Re}u=\log(1/v)$. Since $|L|\asymp\log(1/v)$ and $|g_\beta|\asymp\log(1/v)$ near $1$,
$$
|W(z)P(sg_\beta(z))|^2
\asymp v^{-2\operatorname{Re}s}\bigl(\log(1/v)\bigr)^{2d-2\beta\operatorname{Re}s}.
$$
The two-sided constants may depend on $s,\beta,P$ and are uniform in the disk sufficiently near $1$. Away from that neighborhood the functions involved are bounded. For $\operatorname{Re}s>0$ the displayed model is eventually decreasing in $v$. On circles of radius $r\ge1/2$,
$$
|1-r e^{it}|^2=(1-r)^2+4r\sin^2(t/2)\ge c^2t^2 \qquad (|t|\le\pi)
$$
for a positive absolute constant $c$. Whenever the boundary model is integrable, it therefore dominates the radial squared moduli, up to a uniform constant. For $\operatorname{Re}s<0$ the model is bounded, and for $\operatorname{Re}s=0$ it is dominated by an integrable logarithmic power. Fatou's lemma gives failure of the $H^2$ condition whenever the boundary model diverges. Applying the substitution $x=\log(1/|t|)$ to the model gives
$$
W P(sg_\beta)\in H^2
\quad\Longleftrightarrow\quad
\operatorname{Re}s<\tfrac12
\quad\text{or}\quad
\bigl(\operatorname{Re}s=\tfrac12\ \text{and}\ \beta>2d+1\bigr).
$$
In particular, for every $\beta>1$ the exponential membership test misses precisely the punctured boundary circle of the true spectrum.

## A direct counterexample at the point 2

Take $\beta=2$, $\lambda=2$ and put $F=e^{u/2}$. Then $W=F/L$. The exact squared moduli are
$$
|W(z)|^2=\frac{1}{|1-z|\,|L(z)|^2},
\qquad |F(z)|^2=\frac1{|1-z|}.
$$
The Hardy threshold above gives $W\in H^2$ and $F\notin H^2$. Since $u\in\mathrm{BMOA}$, the standard Hardy boundedness theorem gives $1+T_u W\in H^2$. Yet
$$
(I-T_{g_2}/2)F=1+T_u W .
$$
To check the identity, differentiate the left side. Its derivative is $F(u'-g_2')/2=F u'/L=Wu'$, and both sides equal $1$ at zero. This is the unique holomorphic solution with that right-hand side, because a difference $D$ would satisfy $D'=g_2'D/2$ and $D(0)=0$, so $(D e^{-g_2/2})'=0$. Hence $2\in\sigma(T_{g_2})$ although $e^{g_2/2}\in H^2$. The witness uses the classical boundedness theorem and elementary estimates alone.

## The first failed inverse iterate

Fix $\lambda\ne0$ and write $A=I-sT_{g_\beta}$ for $s=1/\lambda$. The equation $AF=h$ has a unique holomorphic solution for every holomorphic $h$ because it is equivalent to $F'-s g_\beta'F=h'$ with $F(0)=h(0)$. Let
$$
P_n(w)=\sum_{k=0}^{n-1}\binom{n-1}{k}\frac{w^k}{k!},
\qquad F_n=e^{s g_\beta}P_n(sg_\beta),\quad F_0=1.
$$
For $n=1$ we have $AF_1=1$. For $n\ge2$, the binomial recursion gives $P_n'=P_{n-1}+P_{n-1}'$. Differentiating $AF_n$ gives the derivative of $F_{n-1}$ and the values at zero are both $1$. Thus $AF_n=F_{n-1}$ for every $n\ge1$, so these are the unique holomorphic inverse iterates of $1$.

On the nonzero spectral circle $\operatorname{Re}s=1/2$. The Hardy threshold gives
$$
F_n\in H^2\quad\Longleftrightarrow\quad \beta>2n-1 \qquad (n\ge1).
$$
Taking $\beta=2M$ makes $F_M\in H^2$ and $F_{M+1}\notin H^2$. In particular $A$ fails to be surjective on $H^2$ and this remains undetected by testing the first $M$ formal inverse images of $1$.

## Machine verification

Boundary.lean uses the radial $H^2$ condition for both semicircles. The bounds are equivalent to the full-circle definition because the two half-circle integrals sum to the full integral and the endpoints have angle measure zero. The unconditional theorem `concrete_boundary_counterexample` verifies, for the explicit $g_2$ and $s=1/2$, the holomorphic branches and derivatives, the uniform Hardy bound for $W=e^{g_2/2}$, and the absence of any Hardy-bounded solution of
$$
f(0)=W(0),\qquad f'(z)=W'(z)+g_2'(z)f(z)/2\quad (|z|<1).
$$
The solution on holomorphic functions is actually $G=W(1+g_2/2)$. The formal comparison bounds the squared modulus of $F=e^{u/2}$ above by a constant plus $16|G|^2$ and excludes $G$ by Fatou's lemma and the reciprocal singularity. Thus the theorem verifies the $M=1$ witness with right-hand side $W$ itself. The written identification uses the complex fundamental theorem of calculus, and BMOA boundedness turns the Volterra expression into a bounded operator on $H^2$. The statements for every point of the circle and arbitrarily many iterates are established in the written proof.
