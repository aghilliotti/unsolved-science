# Root-exponential singular value decay for the composite Hausdorff moment operator

Gerth and Hofmann's Open Question 2 asks whether the inverse problem with \(A=B^{(H)}\circ J:L^2(0,1)\to\ell^2\) is moderately or exponentially ill-posed. Here \((Jf)(s)=\int_0^s f(t)\,dt\), and \((B^{(H)}z)_j=\int_0^1 s^{j-1}z(s)\,ds\) for \(j\ge1\). There are positive constants \(a,b,c,d\) such that

\[
a e^{-b\sqrt n}\ \le\ s_n(A)\ \le\ c e^{-d\sqrt n}\qquad(n\ge1). \tag{1}
\]

Thus the problem is exponentially ill-posed with exponent \(\theta=1/2\) in the paper's Definition 1, and no larger exponent can satisfy its decay bound. Equation (7) prints \(\exp(+C_2 n^\theta)\) with \(C_2>0\). The discussion and question concern decay, so the exponential bound here uses \(\exp(-C_2 n^\theta)\). This is root-exponential, and the lower estimate rules out geometric decay \(O(e^{-cn})\). The proof applies to the exact operator between the two infinite-dimensional spaces. [Gerth and Hofmann, Open Question 2 and Definition 1](https://www.tu-chemnitz.de/mathematik/ip/fulltext/GH_2022.pdf)

## Reduction to a weighted moment operator

Fubini gives

\[
(Af)_j=\frac1j\int_0^1(1-t^j)f(t)\,dt.
\]

For \(\beta>0\), set \((T_\beta f)_j=j^{-\beta}\int_0^1t^j f(t)\,dt\). The rows have squared norm \(j^{-2\beta}/(2j+1)\), which is summable, so \(T_\beta\) is Hilbert–Schmidt. The operator \(A=R-T_1\), where \((Rf)_j=j^{-1}\int_0^1 f(t)\,dt\), differs from \(-T_1\) by rank one. The singular value inequalities for a sum with a rank-one operator give

\[
s_{n+1}(T_1)\le s_n(A),\qquad s_{n+1}(A)\le s_n(T_1). \tag{2}
\]

It suffices to prove the bounds in (1) for \(T_1\). Both estimates below work for every fixed \(\beta>0\).

## Upper bound by dyadic row approximation

Fix \(m\ge1\). Keep only the rows with \(j<2^m\), and split them into dyadic blocks \(2^r\le j<2^{r+1}\) for \(0\le r<m\). In block \(r\), let \(p_r=3\cdot 2^{r-1}\) and approximate the row \(j^{-\beta}t^j\) by

\[
j^{-\beta}t^{p_r}\sum_{k=0}^{m-1}\frac{((j-p_r)\log t)^k}{k!}.
\]

These rows lie in the span of at most \(m\) functions per block, so the resulting operator \(F_m\) has rank at most \(m^2\). For every real \(p>0\) and integer \(k\ge0\),

\[
\left\|t^p(\log t)^k\right\|_{L^2(0,1)}^2=\frac{(2k)!}{(2p+1)^{2k+1}}.
\]

This follows by substituting \(u=-\log t\) and integrating the exponential moment. The inequality \((2k)!/(k!)^2\le4^k\) bounds the \(k\)-th Taylor term in \(L^2\) norm by \((2p_r+1)^{-1/2}(2|j-p_r|/(2p_r+1))^k\), before the factor \(j^{-\beta}\). The ratio is at most \(1/3\) throughout the block. In particular the expansion converges in \(L^2\), with the pointwise exponential identifying its limit, and the squared row error is at most \(C j^{-2\beta}2^{-r}3^{-2m}\). Summing those errors over all retained rows gives at most \(C_\beta3^{-2m}\) because each block contributes at most \(C2^{-2\beta r}3^{-2m}\). The omitted rows have total squared norm bounded by \(C_\beta2^{-2\beta m}\). Therefore

\[
s_{m^2+1}(T_\beta)\le\|T_\beta-F_m\|\le\|T_\beta-F_m\|_{\mathrm{HS}}
\le C_\beta(3^{-m}+2^{-\beta m}). \tag{3}
\]

Taking \(m=\lfloor\sqrt{n-1}\rfloor\) for \(n\ge2\) proves the upper bound.

## Lower bound from a Cauchy submatrix

For a given \(n\), put \(m=\lceil\sqrt n\rceil\). Select \(n\) row indices

\[
j_k=\left\lceil 8m(1+1/m)^k\right\rceil,\qquad u_k=j_k+\tfrac12,\qquad 1\le k\le n.
\]

With \(r=1+1/m\) and \(v_k=8mr^k\), the bounds \(v_k\le u_k\le v_k+3/2\) imply

\[
\log(u_{k+1}/u_k)\ge\log r-\log(1+3/(2v_k))
\ge\frac1{2m}-\frac3{16m}>\frac1{4m}. \tag{4}
\]

These indices are distinct, and \(u_n\le8me^m+3/2\). The corresponding principal submatrix of \(T_\beta T_\beta^*\) is

\[
K_{k\ell}=\frac{j_k^{-\beta}j_\ell^{-\beta}}{u_k+u_\ell},\qquad
K=DCD,\quad D_{kk}=\frac{j_k^{-\beta}}{\sqrt{2u_k}},\quad
C_{k\ell}=\frac{2\sqrt{u_k u_\ell}}{u_k+u_\ell}.
\]

The classical Cauchy determinant formula, with the diagonal normalization shown above, gives

\[
\det C=\prod_{k<\ell}\left(\frac{u_\ell-u_k}{u_\ell+u_k}\right)^2.
\]

The same formula for each principal minor and the cofactor identity give

\[
(C^{-1})_{kk}=\prod_{\ell\ne k}\left(\frac{u_\ell+u_k}{u_\ell-u_k}\right)^2.
\]

Let \(g(x)=\log\coth(x/2)\) on \(x>0\). It is positive, decreasing and integrable because it grows logarithmically near zero and decays exponentially at infinity. With \(\delta=1/(4m)\), (4) gives

\[
\log(C^{-1})_{kk}\le4\sum_{j\ge1}g(j\delta)
\le 4\delta^{-1}\int_0^\infty g(x)\,dx = C_0m. \tag{5}
\]

Here the factor 4 accounts for the squared ratios and the indices on both sides of \(k\). All these matrices are positive definite since they are Gram matrices of distinct monomials after positive diagonal rescalings. Thus \(\lambda_{\min}(C)\ge1/\operatorname{tr}(C^{-1})\ge n^{-1}e^{-C_0m}\). Moreover

\[
\min_k D_{kk}\ge 2^{-1/2}(8me^m+3/2)^{-\beta-1/2}.
\]

The min–max principle in the coordinate subspace of the chosen rows gives

\[
s_n(T_\beta)^2\ge\lambda_{\min}(K)\ge\lambda_{\min}(C)(\min_k D_{kk})^2.
\]

Combining these bounds and using \(m=\lceil\sqrt n\rceil\) proves \(s_n(T_\beta)\ge a_\beta e^{-b_\beta\sqrt n}\) after absorbing the polynomial factors. Equations (2) and (3) now give (1).

## Comparison with earlier bounds

The original question reports a gap between the analytical estimates and the rapid decay visible in finite discretizations. Hofmann and Mathé's Theorem 5.1 gives the polynomial upper bound \(O(n^{-3/2})\), and Kindermann and Hofmann's Proposition 1 summarizes that bound and the previously established lower bound of order \(e^{-cn}\). Their §3 discusses why the numerical evidence does not answer the infinite-dimensional question. Gerth's separate numerical study also reports rapid decay for finite discretizations. [Hofmann and Mathé, Theorem 5.1](https://arxiv.org/abs/2111.01036) [Kindermann and Hofmann, Proposition 1 and §3](https://arxiv.org/html/2401.14701v2) [Gerth, numerical singular values](https://epub.oeaw.ac.at/0xc1aa5572%200x003d74c3.pdf)

Kindermann's Theorem 5 uses an initial principal submatrix and a Cauchy determinant to bound the eigenvalues of a weighted Hilbert matrix. For weights \(1/j\) and nodes \(j-1/2\), it gives a polynomial upper bound and a weaker lower bound of order \(e^{-cn^2}\) for the eigenvalues. The lower bound here uses geometrically spaced rows and the diagonal of their normalized inverse, which controls the least eigenvalue directly. The upper bound follows from the dyadic Taylor approximation. Werner and Hofmann's later §4.1 studies the uncomposed noncompact moment operator. For the compact composite, (1) establishes the sharp power \(1/2\) of the singular-value index on the logarithmic scale. [Kindermann, Theorem 5](https://arxiv.org/html/2402.05503v1) [Werner and Hofmann, §4.1](https://doi.org/10.1080/01630563.2025.2451922)

The weighted rows can also be viewed as discrete Laplace samples. With \(x=-\log t\) and \(F(x)=e^{-x/2}f(e^{-x})\), the sample nodes are \(j+1/2\) and the target measure has atoms of mass \(j^{-2\beta}\). This connects the problem to Hardy-space Carleson embeddings of the type studied by Parfenov. The two bounds above use the actual discrete samples. In particular, the lower bound depends on the available log-spaced row indices. [Parfenov, singular numbers of the Carleson embedding](https://doi.org/10.1070/SM1988v059n02ABEH003148)
