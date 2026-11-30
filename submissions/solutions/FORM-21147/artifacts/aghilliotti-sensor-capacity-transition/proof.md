# Vanishing rates dominate under the increasing network capacity law

Murayama and Davis conjecture in §V that, for the dynamical capacity law \(RL=C L^\gamma\), the optimal individual data rate \(R\) has a first-order transition as the noise changes. In the paper's Bernoulli rate-distortion model, for every \(C>0\), \(0<\gamma<1\), and \(0<p<1/2\), the global infimum of majority error over sensor counts is zero. Every sequence approaching this infimum must have \(R\to0\). Thus there is no interior noise transition of the global optimal rate in this model when rates can approach zero. [Murayama and Davis, §V and Figure 6](https://www.jmis.org/journal/jmis/jmis-3-2/pdf/jmis-3-2-21.pdf#page=5)

## The Bernoulli model

Use the exchangeable, conditionally independent reconstruction model of the paper's equations (1)–(3). At rate \(R\in(0,1]\), the ideal binary rate-distortion test channel has distortion \(D\in[0,1/2)\) given by \(R=1-h_2(D)\). Here \(h_2\) uses logarithms base 2. A sensor bit has acquisition error \(p\), so the reconstructed bit has error probability
\[
q=p+(1-2p)D=\frac{1-(1-2p)z}{2},\qquad z=1-2D.
\]
Take \(L\) independent copies conditional on the target bit. For odd \(L\) the majority error is the probability that a \(\operatorname{Bin}(L,q)\) variable is at least \((L+1)/2\). The same upper bound below applies to either tie rule for even \(L\) by including the tie as an error.

The ideal rate satisfies \(R\le z^2\). In fact
\[
R=\frac{(1+z)\log(1+z)+(1-z)\log(1-z)}{2\log2}
=\frac1{\log2}\sum_{j=1}^{\infty}
  \frac{z^{2j}}{(2j-1)(2j)}.
\]
The series follows by integrating \(\frac12\log((1+z)/(1-z))=\sum_{j\ge0}z^{2j+1}/(2j+1)\) for \(0\le z<1\). All coefficients are positive and their sum is \(\log2\), by the limit as \(z\uparrow1\). Since \(z^{2j}\le z^2\), the claimed bound follows including \(z=1\).

For \(0<q<1/2\), exponential Markov applied to the event that at least half the reconstructed bits are wrong gives
\[
\operatorname{BER}(L,q)\le
\left(\inf_{t\ge0}\big((1-q)e^{-t/2}+q e^{t/2}\big)\right)^L
=\big(2\sqrt{q(1-q)}\big)^L.
\]
Indeed take \(t=\log((1-q)/q)\). Put \(\alpha=1-2p\). Then
\[
\operatorname{BER}(L,q)\le
(1-\alpha^2 z^2)^{L/2}
\le \exp(-\alpha^2 L z^2/2)
\le \exp(-\alpha^2 R L/2).
\]

Under the section's capacity law \(R=C L^{\gamma-1}\), this gives
\[
\operatorname{BER}(L,q)\le\exp\!\left(-\frac{\alpha^2 C}{2}L^\gamma\right).
\]
All sufficiently large integers \(L\) are admissible and have \(0<R\le1\). The upper bound tends to zero as \(L\to\infty\). For each finite \(L\), the event that every reconstruction is wrong has probability \(q^L>0\), and is a majority error. Thus no finite \(L\) attains zero. Every sequence of sensor counts with errors tending to zero must eventually exceed each fixed bound on \(L\), because the admissible set below that bound is finite and each error is positive. Hence its rates tend to zero.

## The exact large-deviation objective

The same conclusion holds when optimizing the exact large-deviation exponent. At a fixed \(R\) and fixed \(p\), the factor \((2\sqrt{q(1-q)})^L\) in the upper bound has the correct exponent. For odd \(L\), the single majority-boundary term gives
\[
\operatorname{BER}(L,q)\ge
\frac{\sqrt{q/(1-q)}}{L+1}\big(2\sqrt{q(1-q)}\big)^L,
\]
because the largest binomial coefficient is at least \(2^L/(L+1)\). Consequently the per-sensor exponent is \(\kappa=-\frac12\log(1-\alpha^2z^2)\). For fixed \(R\), the baseline capacity \(C=R L^{1-\gamma}\) grows with \(L\). Dividing the exponent by the corresponding scale \(C^{1/(1-\gamma)}\) gives the rate-dependent objective
\[
E_{p,\gamma}(R)=\frac{-\tfrac12\log(1-\alpha^2 z(R)^2)}{R^{1/(1-\gamma)}}
\ge\frac{\alpha^2}{2}R^{-\gamma/(1-\gamma)}\longrightarrow\infty
\quad(R\downarrow0).
\]
Thus the large-deviation criterion itself also favors rates approaching zero for every interior \(p\). The inference concerns the paper's ideal test-channel model and the stated optimization domain. At the endpoint \(\gamma=1\), the same capacity law fixes \(R=C\) whenever the rate is admissible. Additional constraints such as a fixed positive lower rate change the optimization domain.

## Exact transition when the total capacity is fixed

When \(\gamma=0\), the objective does have a threshold. With \(x=z^2\), \(a=\alpha^2\in(0,1)\), and natural logarithms, maximizing \(E_{p,0}\) is equivalent to maximizing
\[
T_a(x)=
\frac{F_a(x)}{G(x)},\qquad
F_a(x)=\sum_{j=1}^\infty\frac{a^j x^j}{j},\quad
G(x)=\sum_{j=1}^\infty\frac{x^j}{(2j-1)(2j)}
\]
on \(0<x\le1\). Extend continuously with \(T_a(0)=2a\). The ratios of coefficients are \(r_j=2(2j-1)a^j\), and \(r_{j+1}/r_j=a(2j+1)/(2j-1)\) strictly decreases to \(a\).

For \(a\le1/3\), all \(r_j\le r_1\) and some inequality is strict. For any \(x>0\), \(T_a(x)\) is a positively weighted average of all \(r_j\), so the unique maximizing point of the extended objective is \(x=0\). For \(a>1/3\), its derivative at zero is positive because \(r_2>r_1\). Its derivative is negative near \(x=1\) because \(F_a,F_a'\) have finite limits, \(F_a(1)>0\), and \(G'\) grows without bound.

To see uniqueness for \(a>1/3\), fix any level \(c>0\). The positive coefficients of \(F_a-cG\), if present, are a finite contiguous block from \(m\) through \(n\), because \(r_j\) first increases and then decreases to zero. Let \(H(x)=x^{-n}(F_a(x)-cG(x))\). The \(j\)-th coefficient of \(x^{n+1-m}H'(x)\) is the coefficient of \(F_a-cG\) multiplied by \(j-n\), at exponent \(j-m\). For \(j<m\) it is nonnegative and its exponent is negative. For \(j\ge m\) it is nonpositive and its exponent is nonnegative. Thus every term in this rescaled derivative is nonincreasing on \(0<x<1\), and the convergent series is nonincreasing there. Therefore \(H'\) changes sign at most once from positive to negative, so \(\{x:T_a(x)>c\}=\{x:H(x)>0\}\) is an interval. Two distinct interior maximizers would force \(T_a\) to be constant between them. Analyticity and the derivative signs exclude that. Thus the optimizer is unique and lies in \(0<x<1\).

The extended \(T_a(x)\) is jointly continuous on each compact set with \(0<a<1\) and \(0\le x\le1\). At \(x=0\) this follows by canceling the factors \(x\) in the two series. Any subsequential limit of maximizing points when \(a\) varies must maximize the limiting objective, so uniqueness gives continuity. Hence the exact threshold is \(p=(1-1/\sqrt{3})/2\), and the optimal fixed-capacity rate tends continuously to zero at the threshold. This concerns the exact Bernoulli objective and provides the fixed-capacity comparison with the dynamical law in §V. [Earlier fixed-capacity Gaussian calculation](https://arxiv.org/abs/0812.2726)

## Verification

The derivation uses only the ideal binary rate-distortion identity and exact binomial bounds. The Lean file verifies the weighted power estimate behind \(R\le z^2\) and the logarithmic inequality used in the exponent bound.
