# Normality does not imply uniform discrepancy under additive perturbations

De Koninck and Kátai let \(q\ge2\) be an integer and let \(\mathcal A\) be the real additive arithmetical functions, where \(h(ab)=h(a)+h(b)\) for coprime \(a,b\). The conjecture in §2, p. 229, asks whether every base-\(q\) normal \(\alpha\) satisfies

\[
\lim_{N\to\infty}\sup_{h\in\mathcal A}
D(h(n)+q^n\alpha:1\le n\le N)=0. \tag{2.1}
\]

The discrepancy \(D\) in the paper uses all half-open subintervals of \([0,1]\). For every integer base \(q\ge2\), there exists a \(q\)-normal real number \(\alpha\) and a **single completely additive** \(h\) for which the discrepancy is at least \(1-1/q\) for every \(N\ge1\). [Original question](https://ac.inf.elte.hu/Vol_044_2015/227_44.pdf)

## Leading-digit cancellation

Write \(e(t)=\exp(2\pi it)\). Suppose \(F\) is a completely multiplicative function with values in the \(q\)-th roots of unity, and write \(F(n)=e(d_n/q)\), where \(d_n\in\{0,\ldots,q-1\}\). Choose \(F\) for which every length-\(k\) word occurs among the \(d_n\) with frequency \(q^{-k}\). The normal-word property is prior work. Indlekofer, Kátai and Klesov study precisely these joint frequencies for integer \(q\ge2\) in their 2010 paper. De Koninck and Kátai's 2014 introduction credits them with the prime-base normal-word result. Najnudel's 2020 Proposition 6.1 gives stronger quantitative control for every integer \(q\ge2\). An elementary proof of the qualitative form used here follows below. [Indlekofer, Kátai and Klesov (2010)](https://link.springer.com/article/10.1007/s10986-010-9085-1) [De Koninck and Kátai (2014)](https://doi.org/10.1155/2014/437814) [Najnudel (2020), §6](https://doi.org/10.1214/20-EJP456)

Define

\[
\alpha=\sum_{n\ge1}d_n q^{-n-1},\qquad
h(n)=-\frac1q\sum_{p\mid n}v_p(n)d_p.
\]

The initial base-\(q\) digit of \(\alpha\) is zero. The word frequencies give the correct limiting visitation frequencies for all base-\(q\) cylinder intervals, hence \(\alpha\) is normal and irrational. Complete multiplicativity gives \(d_n\equiv\sum_{p\mid n}v_p(n)d_p\pmod q\). Thus \(h\) is completely additive and \(h(n)\equiv-d_n/q\pmod 1\). At the same time, \(q^n\alpha\) has fractional part \(d_n/q+u_n\) with \(0\le u_n<1/q\). The strict upper bound follows because normality rules out an eventual tail of \(q-1\) digits. Consequently

\[
\{h(n)+q^n\alpha\}=u_n\in[0,1/q)
\qquad (n\ge1).
\]

Taking the interval \([0,1/q)\) in the paper's discrepancy yields \(D\ge1-1/q\) at every sample size, with the same \(h\).

## A normal multiplicative digit word for every integer base

For each prime \(p\), choose \(F(p)\) independently and uniformly among the \(q\)-th roots, and extend completely multiplicatively. Fix \(k\) and a nonzero vector \(c=(c_0,\ldots,c_{k-1})\in(\mathbb Z/q\mathbb Z)^k\), using representatives in \(\{0,\ldots,q-1\}\). Write

\[
X_n=\prod_{j=0}^{k-1}F(n+j)^{c_j},\qquad S_N=\sum_{n=1}^N X_n.
\]

Independence makes \(\mathbb E[X_n\overline X_m]\) equal to 1 if the exponent of each prime in \(\prod_j(n+j)^{c_j}/\prod_j(m+j)^{c_j}\) is zero modulo \(q\), and 0 otherwise. Fix a position \(j_0\) with \(c_{j_0}\ne0\), and set \(y=(\log N)^4>k\) for large \(N\). Apart from \(O_k(N/y)\) indices \(n\le N\), the number \(n+j_0\) has a prime factor \(p>y\) that occurs exactly once. Indeed, the exceptions consist of numbers with all prime factors at most \(y\) and numbers divisible by \(p^2\) for some \(p>y\). The second set has size at most \((N+k)\sum_{d>y}d^{-2}\). For the first set, take \(\sigma=7/8\). The count of \(y\)-smooth integers up to \(N+k\) is at most

\[
(N+k)^\sigma\prod_{p\le y}(1-p^{-\sigma})^{-1}
\le (N+k)^\sigma\exp(O(y^{1-\sigma}))
=N^{7/8+o(1)}.
\]

The product bound follows from \(-\log(1-p^{-\sigma})\ll p^{-\sigma}\) and summing over all integers up to \(y\). Both exception counts are \(O_k(N/y)\).

For a remaining \(n\), choose such a prime \(p\). Since \(p>k\), it divides none of the other \(n+j\). Its exponent in \(\prod_j(n+j)^{c_j}\) is precisely \(c_{j_0}\ne0\pmod q\), regardless of whether \(q\) is composite. A contributing \(m\) must have \(p\mid m+j\) for at least one \(j\), leaving at most \(k(N/p+1)\) choices. Counting all pairs gives \(\mathbb E|S_N/N|^2\ll_k 1/(\log N)^4\).

At \(N_t=\lfloor e^{\sqrt t}\rfloor\) this second-moment bound is summable. Chebyshev's inequality and Borel–Cantelli, applied at every rational positive threshold, give \(S_{N_t}/N_t\to0\) almost surely. Since \(N_{t+1}/N_t\to1\) and \(|X_n|=1\), the convergence holds for all \(N\). There are countably many pairs \((k,c)\), so almost surely all their nontrivial Fourier means vanish. Fourier inversion on \((\mathbb Z/q\mathbb Z)^k\) now gives frequency \(q^{-k}\) for every word. This supplies the required \(F\).

## The neighboring construction question follows from an earlier theorem

On the same page the authors separately ask for a real number satisfying (2.1). A computable example follows by applying Avigad's 2013 Theorem 2.4, which supplies a computable real \(\beta\) simultaneously uniformly distributed along a uniformly computable family of sequences of distinct integers. Take the family \(b_n=q^{pn}-q^{rn}\) indexed by integers \(q\ge2\) and primes \(p>r\). Each sequence is strictly increasing, and the family is effectively enumerable. Therefore for every such pair and every nonzero integer \(\ell\), \(N^{-1}\sum_{n\le N}e(\ell b_n\beta)\to0\). [Avigad, Theorem 2.4](https://arxiv.org/abs/1203.4126)

To check the quantifier in (2.1), put \(a_n=e(\ell q^n\beta)\) and \(f(n)=e(\ell h(n))\). For any fixed finite set of primes \(P\), the off-diagonal sums in the original paper's Kátai estimate (1.3) are \(o(N)\) by the preceding uniform distribution. With \(A=\sum_{p\in P}1/p\), the limit superior of \(\sup_h|N^{-1}\sum_{n\le N} f(n)a_n|^2\) is at most \(C/A\), where \(C\) is independent of \(h\) and \(P\). Taking larger prime sets makes this zero. Applying Erdős–Turán at any fixed finite frequency cutoff and then increasing the cutoff proves (2.1). Thus Avigad's construction and the original paper's estimate yield one computable \(\beta\) working in every integer base. The contribution here is the discrepancy counterexample to the conjecture. [Original paper, Lemma 1 and Theorem 1](https://ac.inf.elte.hu/Vol_044_2015/227_44.pdf)
