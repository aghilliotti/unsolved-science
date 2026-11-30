# FORM-20629 · The two-dimensional second-order question

In §2 after equation (2), Zagrodny asks whether a twice differentiable convex function on $\mathbb R^2$ can have a Hessian with no limit at the origin. The example below is twice Fréchet differentiable everywhere and globally strongly convex. Its Hessian fails to converge even along the positive horizontal ray. [Zagrodny, §2](https://doi.org/10.1007/s10957-018-1323-4)

Use the classical oscillatory term $g(x)=x^4\sin(1/x)$ for $x\ne0$, with $g(0)=0$. The convex construction adds polynomial terms to bound its negative curvature. [Lantz, real analysis notes, Chapter 5](https://math.colgate.edu/math323/dlantz/extras/notesC5.pdf)

For $x\ne0$,

$$
 g'(x)=4x^3\sin(1/x)-x^2\cos(1/x),\qquad
 g''(x)=(12x^2-1)\sin(1/x)-6x\cos(1/x).
$$

The difference quotient $g(x)/x$ is bounded in modulus by $|x|^3$, so $g'(0)=0$. Then $g'(x)/x$ is bounded in modulus by $4x^2+|x|$, giving $g''(0)=0$. Furthermore,

$$
 |g''(x)|\le12x^2+1+6|x|\le15x^2+4
$$

at every $x\ne0$, and the same bound holds at zero.

Set $h(x)=3x^2+2x^4+g(x)$ and $F(x,y)=h(x)+y^2$. Its gradient is $(h'(x),2y)$ and is itself Fréchet differentiable everywhere, with Hessian $\operatorname{diag}(h''(x),2)$. The bound above gives $h''(x)\ge2+9x^2$. In particular, subtracting $x^2+y^2$ from $F$ leaves a convex function, so $F$ is $2$-strongly convex.

For each integer $n\ge1$ let $a_n=(2\pi n+\pi/2)^{-1}$ and $b_n=(2\pi n-\pi/2)^{-1}$. Both are positive and tend to zero. The cosines of their reciprocals vanish, and the sines are respectively $1$ and $-1$. Thus

$$
 h''(a_n)=5+36a_n^2\longrightarrow5,\qquad
 h''(b_n)=7+12b_n^2\longrightarrow7.
$$

The horizontal Hessian entry has two distinct subsequential limits, so the Hessian has no limit at the origin.

## Radial version

The same scalar construction gives a version analytic away from the origin with no Hessian limit along any ray. Put $\widetilde F(z)=h(\|z\|_2)$. At nonzero $z$, with $r=\|z\|_2$ and $u=z/r$, its gradient is $h'(r)u$ and its Hessian is

$$
 h''(r)uu^{\mathsf T}+\frac{h'(r)}r(I-uu^{\mathsf T}).
$$

Since $h'(0)=0$ and $h''\ge2$, the mean-value theorem gives $h'(r)/r\ge2$. Both Hessian eigenvalues are at least $2$. At zero, $h(r)=O(r^2)$ and $h'(r)/r=6+O(r)$, so the gradient at zero is zero and is differentiable there with derivative $6I$. The full function is again $2$-strongly convex. On a ray with unit direction $u$, the quadratic Hessian entry evaluated on $u$ equals $h''(r)$ and has the same subsequential limits $5$ and $7$.

The Lean proof verifies the separable example using the actual first and second Fréchet derivatives, and checks the exact sine phases giving the two limits. The radial version uses the displayed differentiation formulas.
