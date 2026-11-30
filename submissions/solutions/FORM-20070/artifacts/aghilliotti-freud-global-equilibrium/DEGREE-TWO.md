# Exact local threshold in degree two

This supplementary answer concerns local minimization, which differs from the §4 global assertion. Keep the same quartic weight and external field. Define $m_k=\int_{\mathbb R}x^k e^{-x^4}\,dx$,
$$
 t=\frac{m_2}{m_0+\lambda},\qquad t_0=\frac{m_2}{m_0},\qquad a=\frac{m_4}{m_2}.
$$
Write $F(t)=8at-8t^4+8t^2-2$. There is a unique root $t_*\in(0,t_0)$ of $F$. At degree two the zero configuration $(-\sqrt{t},\sqrt{t})$ is a strict local minimum exactly when $t>t_*$, or equivalently $\lambda < m_2/t_*-m_0$. At equality the zero configuration is not a local minimum.

The monic polynomials in degrees one through three are $x$, $x^2-t$, and $x^3-ax$. Integration by parts gives $m_4=m_0/4$, $m_6=3m_2/4$. The squared-norm ratios of consecutive monic polynomials in degrees two/one and three/two are
$$
 \beta_2=a-t,\qquad \beta_3=\frac{3/4-a^2}{a-t}.
$$
In particular the two strict moment Cauchy–Schwarz inequalities give $t_0<1/2$, $a<1$, and $a>t_0$. By the lowering identity of Garrido–Arvesú–Marcellán, the field quartic in degree two, ignoring its positive constant factor, is
$$
 Q(x)=4x^4+4b x^2-c,\qquad
 b=a-t+\frac{3/4-a^2}{a-t},\qquad c=\frac{t(1-4at)}{a-t}.
$$
For the constant term, evaluating the lowering identity at $s=\sqrt t$ gives $Q(s)=2t/(a-t)$, which yields the displayed $c$. The quartic and denominator are nonzero at both zeros, so the field is analytic nearby. [Garrido–Arvesú–Marcellán, Theorem 3.1](https://www.maths.tcd.ie/EMIS/journals/ETNA/vol.19.2005/pp37-47.dir/pp37-47.pdf)

For the field $V(x)=x^4/2+\frac12\log|Q(x)/x^2|$, symmetry and exact differentiation give $V'(s)=1/(2s)$ and $tV''(s)=F(t)$. The pair interaction contributes the positive semidefinite matrix $(1/(4t))\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$. Consequently the Hessian has eigenvalues $F(t)/t$ and $(F(t)+1/2)/t$. Its linear variation vanishes at the zero configuration. When $F(t)>0$, the Hessian is positive definite. When $F(t)<0$, translating both particles in the same direction decreases their energy to second order.

Since $at_0=1/4$ and $t_0<1/2$, one has $F(0)=-2$, $F(t_0)=8t_0^2(1-t_0^2)>0$, and $F'(t)=8a+16t(1-2t^2)>0$ for $0\le t\le t_0$. Thus the critical parameter $t_*$ exists and is unique. To treat equality, set $u=t_*^2$. The translation test keeps the pair interaction fixed. Evenness of $V$ cancels the odd powers in $V(-s+h)+V(s+h)$. At $t=t_*$ the first nonzero candidate is its quartic term, with coefficient $V^{(4)}(s)/12$. Substitution of $a=(1+4t_*^4-4t_*^2)/(4t_*)$ gives
$$
 t_*^2 V^{(4)}(s)
 =\tfrac32\bigl(256u^4-896u^3+544u^2-176u+1\bigr).
$$
The threshold has $t_*>1/6$ because $F(1/6)<0$ using $a<1$, and $t_0>1/6$ because $at_0=1/4$ and $a<1$. Also $u<1/4$. The polynomial on the right equals
$$
 (1-40u)+544u(u-1/4)+256u^3(u-7/2)<0 .
$$
This supplies a strict energy decrease even at the degenerate threshold.

The accompanying script checks the rational derivative identities and the exact polynomial decompositions symbolically over $\mathbb Q$. The local Hessian and Taylor conclusions use the standard real multivariate derivative test. The degree-two threshold does not address the full local classification for higher even degrees.
