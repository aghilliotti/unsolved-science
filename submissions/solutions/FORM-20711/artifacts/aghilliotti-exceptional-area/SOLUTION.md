# Exceptional area must exceed every linear bound

Bandura, Salo and Skaskiv's Conjecture 2 proposes an exceptional set with volume growing at most as $r^{p-1}$ for the uniform asymptotics in Eq. (3), under the coordinatewise reciprocal gap condition (4). Already in dimension two, the example below forces the exceptional area divided by $r$ to tend to infinity. [Conjecture 2, printed p. 217](https://matstud.org.ua/ojs/index.php/matstud/article/download/382/173#page=6)

## A two-term example

Use the exponent array $\lambda_{j,k}=(j^3,k^3)$ for $j,k\ge0$, and choose

$$
F(z_1,z_2)=1+e^{z_1}.
$$

Its two terms occur at $(j,k)=(0,0),(1,0)$, with both coefficients one. This is an entire multiple Dirichlet series as in Eq. (2). The gap condition in each exponent sequence follows from $(n+1)^3-n^3=3n^2+3n+1\ge(n+1)^2$ and the convergence of the reciprocal-square series.

The triangle inequality and the value at zero imaginary part give $M(x,F)=1+e^{x_1}$. The maximal term is $\mu(x,F)=\max(1,e^{x_1})$. Thus for every real $x=(x_1,x_2)$,

$$
\frac{M(x,F)}{\mu(x,F)}=1+e^{-|x_1|}.
$$

Let $E$ be any exceptional set for Eq. (3). For each $W>0$, the first relation in (3) supplies $R_W$ such that outside $E$, whenever $|x|\ge R_W$, the quotient $M/\mu$ is strictly less than $1+e^{-W}$. Hence every point with $0\le x_1\le W$ and $|x|\ge R_W$ lies in $E$.

For every $r\ge\max(2W,4R_W)$, the rectangle $[0,W]\times[r/4,r/2]$ is contained in $E\cap B_2(r)$. For the absolute-coordinate sum its radius lies between $r/4$ and $W+r/2\le r$. The same bounds hold for Euclidean and maximum norms. The rectangle has area $Wr/4$, so

$$
\frac{\mathrm{meas}_2(E\cap B_2(r))}{r}\ge W/4.
$$

Since $W$ was arbitrary, no $O(r)$ bound is possible. The argument uses the uniform radial limit on the whole plane as stated in Theorem 1. It also applies in the positive quadrant, since the axes have area zero.

For this example, given any positive nondecreasing $\varphi$ tending to infinity, remove the slab of variable width $|x_1|\le\sqrt{\varphi(|x|)}$. Its area up to radius $r$ is at most $4r\sqrt{\varphi(r)}=o(r\varphi(r))$. Both relations in (3) hold outside this set. The formula $m(x,F)=|1-e^{x_1}|$ follows from the reverse triangle inequality and equality when the first imaginary coordinate equals $\pi$. Consequently $m/\mu=1-e^{-|x_1|}$.

## Positive coefficients on the full grid

For an example with all grid coefficients strictly positive, take $F(z_1,z_2)=f(z_1)f(z_2)$, where

$$
f(z)=\sum_{n\ge0}\exp(-n^4+n^3z).
$$

The series converges normally on each complex compact set. For $|\operatorname{Re}z|\le B$ and $n\ge 2B$, the absolute value of the $n$-th term is at most $\exp(-n^4/2)$. Both the maximum modulus over imaginary translates and the maximal term factor as products. The former is attained at zero imaginary part by positivity. The latter is a maximum because the positive terms tend to zero. On $[0,W]$, the first two terms have minimum at least $e^{-1}$, and the maximal term is at most $f(W)$. Therefore

$$
\frac{M(x,F)}{\mu(x,F)}
\ge \frac{M(x_1,f)}{\mu(x_1,f)}
\ge 1+\frac{e^{-1}}{f(W)} \qquad (0\le x_1\le W).
$$

For the second bound, after removing a largest summand, at least one of those two terms remains. The rectangle argument applies with this positive excess. In dimensions $p>2$ the product of $p$ copies of $f$ gives the same conclusion with volume divided by $r^{p-1}$. Use the box $[0,W]\times[r/(4p),r/(2p)]^{p-1}$ for sufficiently large $r$.

## Scope and earlier estimates

The source's Proposition 2 already uses a product and a fixed one-variable set with a fixed positive excess. It obtains a positive lower bound for the normalized volume. Here every bounded first-coordinate interval eventually lies in the exceptional set, with an excess that may shrink with its width. This forces the normalized volume to diverge and answers Conjecture 2. Theorem 1 restates Lutsyshyn and Skaskiv's 1994 whole-space bound with an arbitrarily slowly diverging factor. The older sector estimate uses directional restrictions. [Source, pp. 214–217](https://matstud.org.ua/ojs/index.php/matstud/article/download/382/173#page=3) · [Lutsyshyn and Skaskiv, 1994](https://matstud.org.ua/texts/1994/3/3_041-048.html)

Later papers treat different quotients and exceptional-set geometries. Skaskiv, Bandura, Salo and Dubei's 2025 Corollary 1 compares the modulus and extrema of the real part on one-parameter polylinear boundaries, with an exceptional set of radii. Kuryliak and Salo's 2026 paper compares logarithms in the one-variable Borel relation. The 2026 no-exception theorem uses additional growth conditions in polylinear or multiple-circular exhaustions. None supplies the uniform whole-plane $M/\mu$ estimate proposed in Conjecture 2. [Polylinear comparison, 2025](https://doi.org/10.3390/axioms14030216) · [One-variable Borel relation, 2026](https://doi.org/10.30970/ms.65.1.15-21) · [Polylinear exhaustion, 2026](https://doi.org/10.3390/axioms15090667)

## Verification

ExceptionalSlabs.lean verifies the two-term entire function, exact maximum modulus, reciprocal-gap summability, forced strip, Lebesgue rectangle bound and impossibility of an $O(r)$ exceptional area. The full-support and all-dimensional extensions are written above.
