# Periodic convergence for a rational recurrence with consecutive delays

Conjecture 2 of Ladas, Lugo and Palladino (2012, §2, p. 313) says that for every positive parameter $\alpha$ and every positive integer $k$, every positive solution of

$$z_{n+1}=\frac{\alpha}{1+\prod_{i=1}^{k} z_{n-i}}$$

converges to a solution of period dividing $k+3$. Convergence means $z_n-Z_n\to0$ for a single positive periodic solution $Z$. The theorem below proves the conjecture. At $k=3$ the equilibrium attracts every positive solution exactly for $\alpha\le2$. Above that threshold, the prime-period-six solutions are classified by one analytic curve in logarithmic coordinates. The empty-product case $k=0$ also satisfies the conclusion because it has constant output $\alpha/2$. [Original paper](https://sjm.ba/index.php/sjm/article/download/267/265/268)

The argument extends the residue-coordinate energy method of Zeraoulia (2026), who used it for the two-delay Conjecture 3 in the same paper. The extension uses the symmetry of the whole delay set modulo the proposed period. The two-delay theorem already covers $k=2$ here. The case $k=1$ is an elementary scalar fractional-linear recurrence along the two parities. [Zeraoulia, *Asymptotic Periodicity of a Rational Delay Equation*](https://www.preprints.org/manuscript/202611.0986)

## Symmetric delay theorem

Let $L\ge2$ be an integer. Let $w_d\ge0$ for $1\le d\le L-1$ be integer multiplicities, with $w_d=w_{L-d}$. For $\alpha>0$, every positive solution of

$$x_t=\frac{\alpha}{1+\prod_{d=1}^{L-1}x_{t-d}^{w_d}}$$

converges to a positive periodic solution of period dividing $L$. A factor with weight zero is omitted. Moreover, on every sufficiently late tail,

$$\sum_t \left|\log \frac{x_t}{x_{t-L}}\right|<\infty.$$

### Uniform bounds and the residue state

Set $s=\sum_d w_d$, $m=\alpha/(1+\alpha^s)$ and $M=\alpha/(1+m^s)$. Every output lies in $(0,\alpha)$, which gives $x_t\ge m$ as soon as all used delays refer to outputs. After all used delays also refer to entries at least $m$, we have $x_t\le M<\alpha$. If $s=0$, the bounds both equal $\alpha/2$.

Write $u_t=\log x_t$ and let $I=[\log m,\log M]\subset(-\infty,\log\alpha)$. Discard a finite initial segment so the last $L$ terms and all following terms lie in $I$. Represent the last $L$ logarithms by a vector $v$ on $\mathbb Z/L\mathbb Z$, placing each logarithm in the coordinate given by its time residue. At time $t$ the only updated coordinate is $i=t\bmod L$. Before the update its value is $u_{t-L}$, and coordinate $i-d$ has value $u_{t-d}$ for each $1\le d<L$.

### Energy decrease

On $(-\infty,\log\alpha)$ let

$$g(y)=y-\log(\alpha-e^y),\qquad G(y)=\int_{\log(\alpha/2)}^y g(r)\,dr.$$

Both are real analytic and $G''(y)=\alpha/(\alpha-e^y)>1$. On the open domain $\Omega=(-\infty,\log\alpha)^L$ define

$$E(v)=\sum_iG(v_i)+\frac12\sum_i\sum_{d=1}^{L-1}w_d v_i v_{i-d}.$$

Differentiating the two occurrences of coordinate $i$ in the quadratic sum and reindexing with $d\mapsto L-d$ gives

$$\partial_iE(v)=g(v_i)+\sum_{d=1}^{L-1} w_d v_{i-d}.$$

This formula also applies to the self-complementary delay $d=L/2$ when $L$ is even. Each interaction is between distinct coordinates. The recurrence gives $g(u_t)+\sum_d w_du_{t-d}=0$ by taking logarithms of $(\alpha-x_t)/x_t=\prod_d x_{t-d}^{w_d}$. Thus the update replaces coordinate $i$ by the unique one-variable minimizer of $E$, whose second derivative in that coordinate is at least $1$. Each update decreases $E$ by at least $\tfrac12|u_t-u_{t-L}|^2$.

### Convergence

Let $v^j$ record the residue state after sweep $j$ of $L$ successive updates. Each sweep updates every coordinate once. With $D_j=\|v^{j+1}-v^j\|_2$, summing over the sweep gives

$$E(v^j)-E(v^{j+1})\ge \tfrac12 D_j^2.$$

The gradient component for coordinate $i$ vanishes immediately after that coordinate's update. From then to the end of the sweep, $v_i$ is fixed. The component can change only through its linear interaction with coordinates updated later, each by its corresponding component of $v^{j+1}-v^j$. Therefore

$$|\partial_iE(v^{j+1})|\le\sum_d w_d|v^{j+1}_{i-d}-v^j_{i-d}|\le sD_j,\qquad \|\nabla E(v^{j+1})\|_2\le\sqrt L\,sD_j.$$

The sweep sequence lies in $I^L$, a compact subset of $\Omega$. On that box $E$ is bounded below. As a result the energy decreases to a limit, $D_j\to0$, and every accumulation point is critical and has the same energy. To apply the descent theorem of Attouch, Bolte and Svaiter (Theorem 2.9), extend $E$ by $+\infty$ outside a larger closed box with $I^L$ in its interior and that larger box inside $\Omega$. This extension is proper and lower semicontinuous. In a neighborhood of each accumulation point it is analytic, satisfies the Łojasiewicz gradient inequality, and has the ordinary gradient as its limiting subgradient. The preceding display gives the relative-error hypothesis with positive constant $\max\{1,\sqrt Ls\}$. The sweep decrease gives sufficient decrease, and on a convergent subsequence function values converge by continuity. The theorem gives $\sum_jD_j<\infty$ and convergence of the sweep sequence to one point $v^*\in I^L$. [Attouch, Bolte and Svaiter, Theorem 2.9](https://doi.org/10.1007/s10107-011-0484-9)

Over a sweep the sum of absolute coordinate changes is the $\ell^1$ norm of its total change, at most $\sqrt L D_j$. This proves the absolute sum in the statement and ensures that the intermediate states converge to the same $v^*$. The limiting gradient is zero by the relative-error bound. Consequently the periodic sequence $X_t=\exp(v^*_{t\bmod L})$ obeys the original recurrence at every phase and $x_t-X_t\to0$ by continuity of the exponential.

### Applying the theorem to Conjecture 2

Use $x_t=z_t$, $L=k+3$ and let the weights be one for $2\le d\le k+1$ and zero otherwise. The substitution $t=n+1$ translates delay $i$ in the printed equation to $d=i+1$. The set $\{2,\ldots,k+1\}$ is invariant under $d\mapsto k+3-d$, so the theorem applies. It gives a single positive periodic solution of period dividing $k+3$ and phase-specific convergence for every positive initial condition.

## Sharp transition and exact cycle family at $k=3$

Rewrite the recurrence as $x_t(1+x_{t-2}x_{t-3}x_{t-4})=\alpha$. For a six-periodic solution, denote the even entries, in order $0,2,4$, by $a,b,c$ and their opposite entries $3,5,1$ by $x,y,z$. Put $U=abc$ and $V=xyz$. The six defining equations are equivalent to
$$
a+Ux=b+Uy=c+Uz=\alpha,\qquad
x+Va=y+Vb=z+Vc=\alpha .
$$
For example, the delays from 0 modulo six give phases $4,3,2$, so multiplying the recurrence for phase 0 by its denominator gives $a+(abc)x=\alpha$. Each opposite pair has the same two linear equations.

If $UV\ne1$, the pair solution is unique, so the evens are a common value $a$ and the odds a common value $x$. We then have $a+a^3x=x+x^3a$, or $(a-x)[1+ax(a+x)]=0$. Positivity forces equality. This is the unique equilibrium, since $a+a^4=\alpha$ has exactly one positive root.

If $UV=1$, substituting $x=\alpha-Va$ into $a+Ux=\alpha$ gives $U\alpha=\alpha$, so $U=V=1$. The three opposite pairs sum to $\alpha$. Conversely, any positive even triple $a,b,c$ satisfying
$$
abc=1,\qquad(\alpha-a)(\alpha-b)(\alpha-c)=1,\qquad
0<a,b,c<\alpha
$$
gives the six-periodic solution with opposite entries $\alpha-a,\alpha-b,\alpha-c$. These conditions are necessary and sufficient for the singular branch.

Since each of the three opposite pair products is at most $\alpha^2/4$, multiplying gives $1\le(\alpha^2/4)^3$. Thus this branch is impossible below $\alpha=2$. At equality each pair consists of two ones. For $\alpha>2$, use $(a,b,c)=(t,t^{-1},1)$ with $1<t<\alpha$. The continuous function $(\alpha-t)(\alpha-t^{-1})(\alpha-1)$ on $[1,\alpha]$ has values $(\alpha-1)^3>1$ and $0$ at the endpoints. It is strictly decreasing for $t>1$, since it equals $(\alpha^2+1-\alpha(t+t^{-1}))(\alpha-1)$. There is a unique choice of $t$ in that interval giving value one. This produces a nonconstant cycle. Period two would make the even entries constant at $a$ and the odd entries constant at $x$, forcing $a=x$ by the earlier factorization. Period three would identify each opposite pair, so all entries would equal $\alpha/2$. Hence every nonconstant six-periodic solution has prime period six.

For each $\alpha>2$, the full family has a one-parameter description. Use $u=(\log a,\log b,\log c)$ on the plane $\sum_i u_i=0$, and set
$$
F_\alpha(u)=\sum_{i=1}^3 \log(\alpha-e^{u_i}),\qquad
D_\alpha=\{u:\ \textstyle\sum_i u_i=0,\ u_i<\log\alpha\ \forall i\}.
$$
The equation $F_\alpha(u)=0$ is the complementary-product condition. Each scalar summand has second derivative $-\alpha e^{u_i}/(\alpha-e^{u_i})^2<0$. The only critical point on the plane is zero, since the three first derivatives agree there only when the three coordinates agree. Its value is $3\log(\alpha-1)>0$. The domain $D_\alpha$ is bounded in the plane, and $F_\alpha$ tends to $-\infty$ at its boundary. On every ray from zero, $F_\alpha$ decreases strictly after its initial point. Thus each unit direction in the plane gives exactly one root at positive radius. The derivative along its ray is nonzero, so the implicit function theorem makes that radius depend real analytically on the direction. The allowable even triples $(a,b,c)$ form a single real-analytic simple closed curve in logarithmic coordinates.

Combining this classification with asymptotic periodic convergence proves the sharp global-equilibrium threshold $\alpha\le2$ for $k=3$. The threshold includes the boundary case where the quadratic linearization becomes degenerate.

## Short periods within longer residue rings

Suppose $\ell\mid p=k+3$, and a solution is $\ell$-periodic with one-cycle product $P_\ell$. The delays comprise all residues modulo $p$ except $0,\pm1$. Therefore the defining equation in a phase with value $x_i$ is
$$
x_i+\frac{P_\ell^{p/\ell}}{x_{i-1}x_{i+1}}=\alpha .
$$
For $\ell=4$, cancel the two neighbors against one factor of $P_4$ to write the second term as $P_4^{p/4-1}x_i x_{i+2}$. Subtracting the equations at opposite phases gives $x_i=x_{i+2}$, reducing to period two and hence constancy. For $\ell=6$, let $U,V$ be the even and odd products as above and set $m=p/6$. The two opposite-pair coefficients become $U^mV^{m-1}$ and $V^mU^{m-1}$. Their product is $(UV)^{2m-1}$. In the nonsingular branch, pair uniqueness again gives period two and thus constancy. In the singular branch $UV=1$, and consistency again forces both coefficients, hence both products, to be one. Thus whenever $6\mid k+3$, the nonconstant six-periodic solutions are exactly the same family as at $k=3$, with the same threshold $\alpha>2$.

## A general sufficient condition for nonconstant periodicity

Let $p=k+3$ with $k\ge2$, and use the symmetric residue-coordinate energy for this recurrence. In logarithmic variables $u_i$, its Hessian is $\operatorname{diag}(h'(u_i))+A$, where
$$
h(t)=t-\log(\alpha-e^t), \qquad
A=J-I-C_p .
$$
Here $J$ is the all-ones matrix and $C_p$ the adjacency matrix for immediate neighbors on the $p$-cycle. At a constant solution with value $a>0$, $\alpha=a(1+a^k)$ and $h'(\log a)=1+a^{-k}$. On the first real cosine Fourier mode, the Hessian eigenvalue is
$$
a^{-k}-2\cos(2\pi/p).
$$
Thus the constant solution is not a local minimum whenever
$$
a>(2\cos(2\pi/p))^{-1/k},
$$
which is an explicit sufficient threshold on $\alpha$ through the strictly increasing map $a\mapsto a(1+a^k)$.

A global minimum of the energy exists on the closed box bounded above by $\log\alpha$. To see this, write $u_i=\log\alpha+v_i$ with $v_i\le0$. The quadratic interaction term becomes a sum of nonnegative pair products of the $v_i$ plus constant and linear terms. The single-site energy $G$, with derivative $h$, grows quadratically at $-\infty$, so those linear terms are dominated and the energy is coercive towards the unbounded side of the box. The integral defining $G$ has a continuous extension to $\log\alpha$, because its only singular term is a logarithm of distance to the endpoint. Thus the minimum is attained. It cannot have a boundary coordinate $u_i=\log\alpha$, since $h(t)\to+\infty$ as $t\uparrow\log\alpha$ and lowering that coordinate slightly decreases its one-variable objective. The minimum is therefore interior and critical. When the constant solution has a negative Hessian direction, this global minimum is a different solution of the residue equations, giving a nonconstant positive periodic solution of period dividing $p$.

The same condition produces an open set of initial data that converge to nonconstant periodic solutions, arbitrarily close to the constant initial data. The negative Hessian direction gives points with strictly lower energy than the equilibrium in every neighborhood of its residue vector. These points contain an open set within that neighborhood. At the first step the recurrence uses only the latest $p-2$ of the $p$ coordinates. The two older entries can be supplied freely to initialize the auxiliary energy state without affecting the forward sequence. Projection of the open low-energy set onto the $p-2$ actual initial coordinates gives an open set there. Energy is nonincreasing along each such lift, so its periodic limit cannot be the equilibrium. For $k=3$ this proves that every $\alpha>2$ has open sets of initial data near the equilibrium that approach prime-period-six solutions.

For all $k$, the nonconstant periodic solutions whose periods divide $p$ have neither period two nor period three. If $2\mid p$, there is one more even lag than odd lag in $\{2,\ldots,p-2\}$. Writing the even and odd positive values as $a,b$, the two recurrence equations subtract to $(a-b)[1+(ab)^{p/2-2}(a+b)]=0$. If $3\mid p$, each residue modulo three occurs the same number of times among those lags, and the denominator is independent of the phase, forcing constancy. In particular, when $p$ is prime, every nonconstant periodic solution constructed by the threshold argument has prime period $p$.

## Verification scope

`SymmetricDelay.published_conjecture_two_full` in `Cycles.lean` states the original quantifiers and recurrence, with the earliest initial datum $z_{-k}$ assigned index zero. It produces a positive solution of those same equations with period $k+3$ and convergence of the difference over all times. It uses one explicit analytic premise (`DescentInput`), the application of Attouch, Bolte and Svaiter’s Theorem 2.9 described below.

The verified function is the integral from $0$ of $u\mapsto u-\log(\alpha-\exp(\min(u,c)))$, where $c=\log((M+\alpha)/2)$ and $M$ is the upper bound on the positive trajectory. The clamp gives a globally continuous derivative. On $u<c$ the derivative equals $g(u)$ from the proof above, so the primitive differs from $G$ only by a constant on that interval. All logarithmic sweep states have coordinates at most $\log M<c$. For both the original energy and its clamped representative, the component formula in `gradientEntry` is the gradient in Euclidean coordinates. Each component is checked by `coordinate_gradient`, and continuity of the components gives the ordinary derivative on the open box.

To obtain `DescentInput`, fix any compact box with upper endpoint below $c$ and any sequence in that box satisfying the sufficient-decrease and relative-error premises. The primitive is analytic on $u<c$. Its derivative there is a combination of the analytic exponential and logarithm of a positive argument, and primitives of real-analytic functions on an interval are real analytic. Extend the energy from a larger closed box, still strictly below $c$ and containing the trajectory box in its interior, by $+\infty$. This is a proper lower semicontinuous function with the same gradient and the real-analytic Kurdyka–Łojasiewicz property in an open neighborhood of the entire trajectory box. The step quantity in Lean is exactly the squared Euclidean norm. The componentwise relative error gives the Euclidean relative error with constant $\max(1,\sqrt{k+3}|B|)$, and compactness supplies a convergent subsequence with energy convergence by continuity. These are hypotheses H1–H3 of the published theorem. Its convergence conclusion is the asserted `DescentInput`.

`Cycles.lean` proves the initial bounds that put the actual trajectory in that box, the exact source indexing and lag bijection, the one-coordinate stationarity and decrease, the sweep sufficient-decrease and relative-error estimates, passage from sweep convergence to a stationary limit, and the original periodic equations and all-times convergence. The six-cycle linear classification, exclusion below the threshold and existence above it are included as separate Lean theorems. The geometric description and other ancillary results are proved in writing.
