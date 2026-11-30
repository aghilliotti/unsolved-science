# Continuous attainment selectors for the Amemiya norms

Wiśła asks after Theorem 3.5 whether the assumption that $\Phi(u)/u$ tends to infinity can be weakened for the ordinary Amemiya norm, and whether it can be omitted for $1<p<\infty$ or $p=\infty$. For finite-valued $\Phi$ and $p=1$, the absence of a finite affine asymptote gives an exact boundary for attainment at every nonzero element. Under this weaker condition, the continuous-selector criterion still holds on the entire Orlicz space. For $1<p<\infty$, global nonlinearity suffices for a unique continuous selector. At $p=\infty$ the reciprocal Luxemburg norm is always a continuous selector, and the small-argument condition retained in the question makes it unique. [Wiśła, *Geometric properties of Orlicz spaces equipped with p-Amemiya norms*, §3, pp. 188–189](https://bibliotekanauki.pl/articles/746287.pdf#page=6)

Work on a nonzero, complete, σ-finite nonatomic measure space, as in the source. Write $I_\Phi(x)=\int\Phi(x)\,d\mu$ and let $K_p(x)$ denote the positive minimizers of

$$F_{p,x}(k)=\frac{s_p(I_\Phi(kx))}{k},\qquad k>0,$$

with $s_p(v)=(1+v^p)^{1/p}$ for finite $p$ and $s_\infty(v)=\max(1,v)$. A selector is a function assigning each nonzero $x\in L_\Phi$ one point of $K_p(x)$ and continuous for the Orlicz norm topology. All these norms give the same topology. The results below also use Orlicz functions taking $+\infty$ at a finite cutoff where specifically indicated.

## A general continuity criterion

In inverse scale $t=1/k$, put $H_x(t)=t s_p(I_\Phi(x/t))$. The modular and $s_p$ are convex and $s_p$ is nondecreasing, so $H_x$ is convex by the perspective construction. In detail, if $t=\theta t_1+(1-\theta)t_2$, then $x/t$ is the mixture of $x/t_1,x/t_2$ with weights $\theta t_1/t,(1-\theta)t_2/t$. Applying the modular inequality and then the outer convex inequality gives

$$H_x(t)\le\theta H_x(t_1)+(1-\theta)H_x(t_2).\tag{1}$$

If $x_n\to x$ in Orlicz norm, a subsequence converges pointwise almost everywhere. Indeed, choose $b_n\downarrow0$ with $I_\Phi((x_n-x)/b_n)\le1$ and use the bound $\mu(|x_n-x|>\epsilon)\le1/\Phi(\epsilon/b_n)$ for each $\epsilon>0$. The right side tends to zero, and a subsequence converges almost everywhere. This bound uses the Luxemburg norm formula and $\Phi(u)\to\infty$. For a subsequence with $x_n\to x$ almost everywhere and $t_n\to t>0$, Fatou's lemma and lower semicontinuity of $\Phi$ give $H_x(t)\le\liminf_n H_{x_n}(t_n)$.

Suppose $K_p(x)$ is nonempty and compact, $x_n\to x\ne0$, and $t_n=1/k_n$ for $k_n\in K_p(x_n)$. Put $m_n=\|x_n\|_{\Phi,p}\to m=\|x\|_{\Phi,p}$. Since $H_{x_n}(t)\ge t$, we have $t_n\le m_n$. If a subsequence had $t_n\to0$, take a further subsequence with almost-everywhere convergence. There is a fixed $T$ with $I_\Phi(x_n/T)\le1$ for all $n$, since the Luxemburg norms of the sequence are bounded. We may enlarge $T$ so that it exceeds some minimizing inverse scale $a$ of $H_x$. For every fixed $0<t<T$, apply (1) to $t_n<t<T$ and use $H_{x_n}(T)\le 2T$. Passing to the limit gives $H_x(t)\le m+C t$ with $C=2+m/T$. The convexity of $H_x$, the lower bound $m$, and $H_x(a)=m$ imply $H_x(t)=m$ throughout $0<t<a$. To see this, interpolate between $a$ and $s<t$ and let $s\downarrow0$. This would give unbounded $K_p(x)$. Consequently the inverse scales stay away from zero. Every subsequential positive limit minimizes $H_x$ by the same Fatou inequality. This proves upper semicontinuity at any nonzero $x$ with compact nonempty $K_p(x)$. In particular, whenever all these sets are singletons, their selector is continuous.

## $p=1$ with finite-valued $\Phi$

Let $A=\lim_{u\to\infty}\Phi(u)/u\in(0,\infty]$, which exists by convexity. When $A<\infty$, the function $g(u)=Au-\Phi(u)$ on $u\ge0$ is nonnegative and nondecreasing, since every secant slope of $\Phi$ is at most $A$. A finite affine asymptote exists exactly when $\lim_{u\to\infty}g(u)=B<\infty$. Then $\Phi(u)=Au-B+o(1)$. Choose a positive finite-measure set $E$ with $B\mu(E)<1$, using nonatomicity. For $x=1_E$ every $k>0$ gives

$$F_{1,x}(k)=A\mu(E)+\frac{1-\mu(E)g(k)}k>A\mu(E),$$

while $F_{1,x}(k)\to A\mu(E)$ as $k\to\infty$. Thus $K_1(x)$ is empty.

Suppose that $\Phi$ has no finite affine asymptote. Monotone convergence applied to $\Phi(k|x|)/k$ shows $I_\Phi(kx)/k\to A\int|x|$, with infinite values allowed. If this limit is infinite, $F_{1,x}(k)\to\infty$ at both ends of the positive scale. If it is finite, then $A<\infty$, $x\in L^1$, and $g(u)\uparrow\infty$. In this case $D(k)=\int g(k|x|)\,d\mu$ increases to infinity for $x\ne0$, and

$$F_{1,x}(k)=A\|x\|_1+\frac{1-D(k)}{k}.$$

Hence some finite $k$ yields a value below $A\|x\|_1$, which is the limit of $F_{1,x}$ at infinity. In either case, the positive finite infimum is attained in a compact subinterval of $(0,\infty)$ by lower semicontinuity, and the inverse-scale argument shows that the entire minimizer set is an interval. This proves the exact attainment boundary in the finite-valued class. For instance, $\Phi(u)=|u|-\log(1+|u|)$ has limiting slope one, no affine asymptote, and strict convexity. It satisfies the origin condition from §3, but its tail slope is finite. Strict convexity makes $K_1(x)$ a singleton by strictness in (1), and its selector is continuous by the preceding criterion.

### Necessity of uniqueness for a selector

We extend the local perturbation argument of Chen and Wiśła, Proposition 2, to the finite-valued no-asymptote class established above. Let $K_1(x)=[a,b]$ with $0<a<b<\infty$. On this whole interval the modular is affine, since $I_\Phi(kx)=k\|x\|_{\Phi,1}-1$. For almost every point in the measure space, $k\mapsto\Phi(k|x|)$ is affine on $[a,b]$. Indeed, its convexity defect at the midpoint is nonnegative with integral zero, and equality at an interior point forces affinity. Write the affine function there as $k A_x-B_x$, where $B_x\ge0$ by convexity and $\Phi(0)=0$. At two different interior scales the modular is integrable. Taking linear combinations at these two scales gives $\int B_x=1$. It follows that $B_x>0$ on a set of positive measure.

The open maximal affine intervals of the scalar function $\Phi$ on $(0,\infty)$ are countable. We can therefore choose one interval $(\alpha,\beta)$ with positive intercept magnitude such that a set $E$ of positive finite measure has $k|x|\in(\alpha,\beta)$ for every $a<k<b$. Positive intercept gives $\alpha>0$, and no finite affine asymptote gives $\beta<\infty$. These points of $x$ are uniformly bounded. Choose $E_n\subset E$ with $0<\mu(E_n)\to0$. On $E_n$ replace $x$ by the constant $\beta/a$ to get $x_n^+$ and by the constant $\alpha/b$ to get $x_n^-$. These functions converge to $x$ in the Orlicz norm: the changes are bounded on $E_n$ and $\Phi$ is finite at every argument, so for every fixed positive norm scale the modular of the change tends to zero.

At any $q\in(a,b)$, the right derivative of $F_{1,x}$ is zero. The only changes in the right derivatives of $F_{1,x_n^\pm}$ are integrals over $E_n$ of the change in $J(q|x|)/q^2$, where

$$J(u)=u\Phi'_+(u)-\Phi(u).$$

This follows by differentiating on the bounded set of affected arguments, using local Lipschitzness of the finite convex function. The function $J$ is nondecreasing, and equality at two positive arguments forces $\Phi$ to be affine between them. For $v>u>0$, the secant inequality gives $J(v)-J(u)\ge u(\Phi'_+(v)-\Phi'_+(u))$, which proves both assertions. The replacements put the high argument above $\beta$ and the low argument below $\alpha$. Maximality of the affine interval therefore makes the new right derivatives strictly positive and strictly negative, respectively. Because $H_{x_n^\pm}$ is convex in inverse scale, a positive right derivative of $F_{1,x_n^+}$ at $q$ forbids a minimizer at any $k>q$, and a negative right derivative of $F_{1,x_n^-}$ forbids any minimizer at $k<q$. For the latter assertion, rightward decrease gives a strictly better objective and convexity in the inverse scale rules out a lower-scale minimizer. Letting $q$ range over $(a,b)$ shows every selector takes values at most $a$ along $x_n^+$ and at least $b$ along $x_n^-$. This precludes continuity at $x$. Combined with the compactness criterion, the continuous-selector characterization holds in the finite-valued no-asymptote class. [Chen and Wiśła, *Extreme compact operators from Orlicz spaces to C(Ω)*, Proposition 2](https://www.dml.cz/handle/10338.dmlcz/118556)

### A singleton qualification in the printed statements

On a nonatomic probability space, take the even function defined for $u\ge0$ by $u^2$ up to one, by $2u-1$ from one to two, and by $(u-2)^2+2u-1$ thereafter. It is convex, finite-valued, with $\Phi(u)/u\to0$ at zero and $\Phi(u)/u\to\infty$ at infinity. The constant function $x=1$ has $F_{1,x}(k)\ge2$, with equality exactly for $1\le k\le2$. Thus the displayed Corollary 3.4's literal singleton assertion requires a singleton hypothesis. The cited 1993 Corollary 1 assumes strict convexity for that conclusion. If the same example is truncated by setting $\Phi(u)=+\infty$ for $u>2$, then $K_1(1)=[1,2]$ still holds, but $x\mapsto 2/\|x\|_\infty$ is a continuous selector on the whole nonzero space. For $k\le 2/\|x\|_\infty$, $F_{1,x}(k)$ is nonincreasing because $J(u)\le1$ for $u<2$ and the measure is one. The objective is continuous from below at that endpoint and infinite above. This Orlicz norm topology is the $L^\infty$ topology, by the cutoff and the fact that $\Phi(1)=1$. The extended-valued example shows the scope of the selector characterization.

## $1<p<\infty$

For finite-valued nonlinear $\Phi$, existence follows by the preceding tail argument with $1$ changed to $s_p(I_\Phi(kx))-I_\Phi(kx)$ in the numerator of $F_{p,x}(k)-A\|x\|_1$. If $A\|x\|_1$ is infinite there is nothing to change. If it is finite, nonlinearity gives a positive lower bound on $D(k)$ for large $k$ and $I_\Phi(kx)\to\infty$ for $x\ne0$. Since $s_p(v)-v\to0$ as $v\to\infty$, a finite scale again beats the positive-scale boundary at infinity. With a finite cutoff, take a positive-measure subset on which $|x|$ is bounded below. The objective is infinite at sufficiently large $k$, which supplies compactness directly. These attainment facts also follow from the results cited in the source's Theorem 3.3.

Two different minimizing inverse scales would give the same positive minimum $m=t_1s_p(I_\Phi(x/t_1))=t_2s_p(I_\Phi(x/t_2))$. Hence their modular values are distinct. Strict convexity of $s_p$ makes (1) strict at any interior mixture, contradicting minimality. Thus $K_p$ is a unique continuous selector. The retained small-argument limit $\Phi(u)/u\to0$ already excludes globally linear nonzero $\Phi$, so the source's large-argument hypothesis can be omitted at these $p$. Without nonlinearity, for $\Phi(u)=A|u|$ the finite-$p$ objective decreases to its infimum at infinite $k$, so there is no selector.

## $p=\infty$

Let $u=\|x\|_{\Phi,\infty}$ be the Luxemburg norm, so $u=\inf\{t>0:I_\Phi(x/t)\le1\}$. Lower semicontinuity yields $I_\Phi(x/u)\le1$. Set $q(t)=tI_\Phi(x/t)$, which is nonincreasing by convexity and $\Phi(0)=0$. For $0<t<v<u$ we have $q(t)\ge q(v)>v$, so $q(t)\ge u$ for all $t<u$. Thus $\max(u,q(u))=u$, and $t=u$ is a minimizing inverse scale. The map $x\mapsto1/u$ is therefore always a continuous selector.

Under the small-argument condition $\Phi(v)/v\to0$, this selector is unique. If $0<s<v$ and $\Phi(v)>0$ is finite, then $\Phi(s)/s<\Phi(v)/v$, for equality would force a positive straight segment of $\Phi$ starting at zero. Hence $q(t_1)>q(t_2)$ whenever $0<t_1<t_2$ and both values are positive and finite. For this strictness, integrate the pointwise quotient comparison over the positive-measure set where $\Phi(|x|/t_2)>0$. Any additional minimizing inverse scale would satisfy $t<u$ and $q(t)=u$, forcing $q(v)=u$ at every $t<v<u$, a contradiction. This settles the $p=\infty$ part with the origin condition and without any tail growth assumption.

## Prior scope and reproducibility

The source's Theorem 3.3 already classifies attainment at $p=1$ under the no-asymptote condition and at $1<p<\infty$ under nonlinearity. We give direct proofs of those inputs. The result here uses compact attainment to obtain continuity and extends the 1993 continuous-selector characterization to the strictly weaker finite-valued no-asymptote class at $p=1$. At the Luxemburg endpoint the scale is explicit and the retained origin condition ensures uniqueness. The 1993 result assumes a finite-valued N-function. Wiśła's later [*Orlicz spaces equipped with s-norms*](https://doi.org/10.1016/j.jmaa.2019.123659) develops the attainability interval and semi-Fatou and Köthe duality results. This work answers the selector questions in §3.

`Attainment.lean` checks the inverse-scale convexity argument excluding escape to zero, strict convexity at the midpoint for $1<p<\infty$, the Luxemburg threshold and its uniqueness comparison, the small-indicator nonattainment inequality, and the exact minimizing interval for the finite-valued counterexample. The measure-theoretic details and the perturbation argument are proved above.
