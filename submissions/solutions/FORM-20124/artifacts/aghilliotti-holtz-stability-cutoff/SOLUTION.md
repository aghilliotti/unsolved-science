# The exact positive-stability cutoff for Holtz’s Toeplitz–Hessenberg family

Holtz and Schneider, *Open problems on GKK τ-matrices*, Linear Algebra and its Applications 345 (2002), 263–267, §3, Problem 3a for class (i), ask for the largest order through which every member of Holtz’s family $A_{n,k,t}$ is positive stable. The class has positive integers $n,k$ and $0<t<1$. Positive stability means that every eigenvalue has strictly positive real part. In this class the answer is **27**. There is an unstable member of order 28 at $k=11,t=1/100$.

[Problem source](https://people.math.wisc.edu/hans/paper_archive/other_papers/hs144.pdf#page=3) · [Original construction, §2](https://arxiv.org/pdf/math/0512586#page=2)

## The exact polynomial family

Take the construction with unit first subdiagonal, zeros below it, and constant upper diagonals $a_0,a_1,\ldots$. Set $d_0=1$ and $d_j=t^{\max(0,j-k-1)}$ for $j\ge1$. Holtz prescribes the leading $j$-by-$j$ principal determinant $d_j$. Define $c_i=(-1)^i a_i$. Expanding the first row gives $d_j=\sum_{i=0}^{j-1}c_i d_{j-i-1}$. The minor of a first-row entry in column $i+1$ has a triangular block with diagonal one in the first $i$ columns and a remaining Toeplitz–Hessenberg block of order $j-i-1$. Thus

$$c_0=1,\qquad c_i=d_{i+1}-\sum_{h=0}^{i-1}c_h d_{i-h}\quad(i\ge1).$$

In particular $c_i=0$ for $1\le i\le k$. If $k\ge n-1$, the matrix is unit lower triangular and all eigenvalues are one.

Let $p_j(x)=\det(xI+A_{j,k,t})$. Adding $xI$ changes only the signed coefficient $c_0$ in this expansion, so

$$p_0(x)=1,\qquad p_j(x)=(1+x)p_{j-1}(x)+\sum_{i=1}^{j-1}c_i p_{j-i-1}(x).$$

The certificate constructs these monic polynomials over $\mathbb Z[t]$. The recurrence includes parameters outside the original example $n=2k+2$.

## Universal stability through order 27

Write $p_n(x)=\sum_{h=0}^{n}b_h x^{n-h}$, extending the coefficients by $b_h=0$ outside $0\le h\le n$. The Hurwitz matrix has zero-based entry $b_{2j-i+1}$ at $(i,j)$. By the Routh–Hurwitz criterion, $A_{n,k,t}$ is positive stable exactly when the leading principal determinants of this matrix are all positive. Holtz also used Hurwitz matrices in the original instability proof.

For each $3\le n\le27$, $1\le k\le n-2$, and leading order $1\le h\le n$, the certificate computes the Hurwitz determinant $D_{n,k,h}(t)$ in $\mathbb Z[t]$ by fraction-free elimination. For a determinant $D$ of degree $e$, it computes the entire coefficient list of

$$(1+u)^e D\!\left(\frac{u}{1+u}\right).$$

Every list consists of nonnegative integers and contains a positive coefficient. Thus the transformed polynomial is strictly positive for every $u>0$. The change of variable $t=u/(1+u)$ ranges over exactly $(0,1)$, and $1+u>0$, proving strict positivity for every allowed $t$. The triangular case covers all remaining choices, including $n=1,2$.

## Failure at order 28

Set $n=28$, $k=11$, $t=1/100$. The checker builds the concrete rational first row from the prescribed determinants. It scales the full matrix by the positive number $100^{28}$, giving an integer matrix $B$, and computes $\det(xI+B)$ directly. Its 25th leading Hurwitz determinant is strictly negative. Hence $B$, and therefore $A_{28,11,1/100}$, fails positive stability. The negative determinant rules out closed-left-half-plane roots for $p(x)=\det(xI+B)$. If all roots were in the closed left half-plane, $p$ would be the coefficientwise limit of the strictly Hurwitz polynomials $p(x+\epsilon)$ as $\epsilon\downarrow0$, so its Hurwitz determinants would be nonnegative.

This gives the cutoff for the Toeplitz–Hessenberg subclass. The general stability thresholds for the GKK and $\tau$-matrix classes in parts (ii)–(iv) remain separate.

## Reproduction and prior results

Install `python-flint==0.9.0` and run `python verify.py` from this artifact directory. FLINT performs exact integer polynomial division, characteristic-polynomial computation and integer determinant computation. The checker enforces exact divisibility at each fraction-free elimination step and verifies each transformed coefficient sign.

Holtz (1999), §2, established instability for a large-order subfamily and provided the explicit order-44 example $A_{44,21,1/2}$. Holtz and Schneider (2002), §3, ask for the sharp cutoff and mention numerical evidence of smaller unstable examples. Upstream PR #1115 is a catalog specification audit that lists the questions and discusses the known $M$-matrix Newton inequality. The audit leaves the stability cutoff open.

[Holtz, 1999](https://doi.org/10.1016/S0024-3795(99)00002-6) · [Holtz and Schneider, 2002](https://doi.org/10.1016/S0024-3795(01)00492-X) · [Specification audit #1115](https://github.com/Okidoki9903/unsolved-science/pull/1115)
