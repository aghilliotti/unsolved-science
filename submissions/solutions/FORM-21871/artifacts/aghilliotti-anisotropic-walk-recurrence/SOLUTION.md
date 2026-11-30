# An exact recurrence criterion for the anisotropic planar walk

Question 1 of Csáki and Földes asks for a necessary and sufficient criterion for recurrence. Their walk moves from height \(j\) to each vertical neighbor with probability \(p_j\), and to each horizontal neighbor with probability \(1/2-p_j\), where \(0<p_j\le1/2\) and some \(p_j<1/2\). Put
\[
 a_j=\frac{1-2p_j}{2p_j},\qquad A(r)=\sum_{|j|\le r} a_j .
\]
Then the walk is recurrent exactly when
\[
 \boxed{\displaystyle \sum_{r=1}^\infty \frac{1}{\sqrt{r A(r)}}=\infty.}
\tag{1}
\]
The finitely many initial terms with \(A(r)=0\) are omitted. Equivalently one can sum \(\min\{1,(rA(r))^{-1/2}\}\) and take that term as 1 when \(A(r)=0\). The criterion requires neither bounded weights nor symmetry between the positive and negative heights. [Csáki–Földes, Section 2, Question 1](https://www.mdpi.com/1099-4300/26/12/1082)

## Green function on a killed strip

Give the vertical edges conductance 1 and give every horizontal edge at height \(j\) conductance \(a_j\). The conductance walk has total conductance \(d_j=2+2a_j=1/p_j\) at a vertex and has exactly the stated transition probabilities.

For \(N\ge1\), kill the walk when it exits the strip \(\mathbb Z\times[-N,N]\). The full conductance degree is retained at the boundary, corresponding to Dirichlet values zero outside the strip. Let \(P_N\) be its killed transition operator, \(D_N\) the diagonal degree operator, and \(L_N=D_N(I-P_N)\) its Dirichlet conductance Laplacian. The killed Green function at the origin is
\[
 G_N(0,0)=d_0(L_N^{-1})_{(0,0),(0,0)}.
\tag{2}
\]
Indeed the probability of exiting within \(2N+1\) steps is bounded below uniformly over starting points in the strip by \((\min_{|j|\le N}p_j)^{2N+1}>0\), by following only upward moves until exit. Thus the killed Green sum converges. The powers are summable also as operators on degree-weighted \(\ell^2\): reversibility makes the row-sum bound a column-sum bound with respect to degree weights, so the Schur bound applies. Multiplication by \(D_N\) gives (2).

The horizontal Fourier transform on \(\ell^2(\mathbb Z)\), normalized with measure \(d\theta/(2\pi)\), decomposes \(L_N\) into matrices
\[
 H_N(t)f(j)=2 f(j)-f(j-1)-f(j+1)+t a_j f(j),
 \qquad t=2(1-\cos\theta),
\]
where \(f(-N-1)=f(N+1)=0\). Each matrix is positive definite, with smallest eigenvalue bounded below uniformly in \(\theta\) by that of the Dirichlet vertical Laplacian. The Fourier transform of the point mass at \((0,0)\) is the same vertical point mass in each fiber. Thus
\[
 G_N(0,0)=\frac{d_0}{2\pi}\int_{-\pi}^{\pi} g_N(t)\,d\theta,
 \qquad g_N(t)=(H_N(t)^{-1})_{0,0}.
\tag{3}
\]
In finite dimensions, Cauchy–Schwarz in the positive definite form of \(H_N(t)\), with equality at its normalized inverse applied to the point mass, gives
\[
 g_N(t)^{-1}
 =\min_{f(0)=1,\ \mathrm{supp}(f)\subseteq[-N,N]}
 \left(\sum_{j\in\mathbb Z}|f(j+1)-f(j)|^2
       +t\sum_{j\in\mathbb Z}a_j|f(j)|^2\right).
\tag{4}
\]
The admissible sets in (4) increase with \(N\), so \(g_N(t)\) increases to the reciprocal capacity over all finitely supported \(f\). Denote the limit by \(g(t)\). On the stochastic side, monotone convergence of the killed visit counts gives the full Green function. Hence (3) continues to hold for that function with \(g\). The walk is irreducible under the stated hypotheses, and it is recurrent exactly when its expected number of visits to the origin is infinite.

## Two-sided bound for the vertical energy

For \(t>0\), define the integer radius
\[
 R(t)=\min\{r\ge1:r t A(r)\ge1\}.
\]
It is finite because some \(a_j>0\) and \(A(r)\) is nondecreasing. Let \(E(f)\) denote the energy in (4). If the first sum in that energy is at least \(1/(4R(t))\), the same lower bound holds for \(E(f)\). Otherwise Cauchy–Schwarz along the \(|j|\) vertical steps from 0 gives
\[
 |f(j)-1| \le \sqrt{|j|\sum_i |f(i+1)-f(i)|^2}<1/2
 \qquad (|j|\le R(t)).
\]
The potential energy alone is then at least \(t A(R(t))/4\ge1/(4R(t))\). It follows that \(g(t)\le4R(t)\).

If \(R(t)\ge2\), put \(r=R(t)-1\) and take the tent \(f(j)=(1-|j|/r)_+\). Its squared-gradient sum is \(2/r\), and its potential energy is at most \(tA(r)<1/r\). Thus \(g(t)\ge r/3\ge R(t)/6\). These bounds apply already on a finite strip containing the tent. When \(R(t)=1\), the upper bound shows that region has finite contribution to (3). Consequently recurrence is equivalent to divergence of the integral of \(R(2(1-\cos\theta))\).

For an integer \(r\ge1\), the event \(R(t)>r\) is equivalent to \(r t A(r)<1\), including when \(A(r)=0\). On \([0,\pi]\), \(2(1-\cos\theta)\) lies between \(4\theta^2/\pi^2\) and \(\theta^2\). The length of the set of frequencies with \(R(t)>r\) is therefore bounded above and below by constant multiples of \(\min\{1,(r A(r))^{-1/2}\}\). Integrating the integer tail sum for \(R\) and applying Tonelli proves (1).

## A recurrent counterexample to the suggested converse

Set \(a_j=\lceil\log_2(|j|+2)\rceil^2\) and \(p_j=1/(2+2a_j)\). These are valid row probabilities. Summing over a fixed positive fraction of the outermost rows for the lower bound and over all rows for the upper bound gives \(A(r)\asymp r(\log r)^2\). Thus (1) diverges by comparison with \(\sum 1/(r\log r)\). The sufficient series in Equation (6) of Csáki and Földes instead converges, since
\[
 \sum_{|j|\le r} p_j^{-1}=2(2r+1)+2A(r)\asymp r(\log r)^2.
\]
This settles negatively the converse discussed immediately before their Question 1. More generally, row weights of order \((\log (|j|+2))^\alpha\) with \(\alpha\ge0\) have the exact recurrence boundary \(\alpha=2\), including recurrence at the boundary. [Csáki–Földes, Equation (6)](https://www.mdpi.com/1099-4300/26/12/1082)

Brémont's stratified-walk recurrence criteria allow horizontal drift and more general jump distributions. In his 2016 model, the total horizontal step probability lies in \([\delta,1-\delta]\) uniformly over the rows for some \(\delta>0\). The zero-drift specialization of his Theorem 1.2 gives a harmonic series and hence recurrence. The 2017 model also imposes uniform lower bounds on its vertical and total horizontal step probabilities. Csáki and Földes allow vertical probabilities tending to zero and rows with no horizontal edges. Our proof uses reversibility and applies to both of these cases. [Brémont 2016, Section 1.1 and Theorem 1.2](https://perso.math.u-pem.fr/bremont.julien/julien_fichiers/Fichiers/mamith.pdf) [Brémont 2017, Hypotheses 1.1](https://alea.math.cnrs.fr/articles/v14/14-36.pdf)

Run `python3 verify.py` for exact rational checks of (2)–(4) on finite cylinders and of the energy bounds on heterogeneous strip inputs. These checks verify finite identities and inequalities used in the proof. The monotone-limit and series comparison arguments establish the infinite-volume classification.
