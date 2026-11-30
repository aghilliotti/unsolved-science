# Counting characteristic heights of upper Hessenberg Toeplitz Bohemians

Juana Sendra asks in Sections 5 and 7 for the cardinality of the stratum at a prescribed characteristic height. We count every height in every order \(n\ge 1\) for the upper Hessenberg Toeplitz family with fixed subdiagonal \(s\in\{-1,1\}\) and Toeplitz parameters \(t_1,\ldots,t_n\in\{-1,0,1\}\) on and above the diagonal. The height is the greatest absolute coefficient of \(\det(zI-M)\). [Source paper](https://doi.org/10.5206/mt.v4i4.21827)

## Counting formula

Write \(N(n,H)\) for the number of matrices of height at most \(H\). Set \(N(n,H)=0\) for \(H<1\). The count at height exactly \(H\) is \(N(n,H)-N(n,H-1)\). For \(H\ge1\), set \(g=\max(1,n-H+1)\). If \(2g>n\), the answer is \(N(n,H)=3^{n-g+1}\). Otherwise, set \(J=\{g,g+1,\ldots,n-g\}\). For \(u\in\{-1,0,1\}^{J}\), define
\[
c_m(u)=[z^m x^n]\frac{1}{1-zx+\sum_{k\in J}u_k x^k}.
\]
The count is
\[
N(n,H)=\sum_{u\in\{-1,0,1\}^{J}} {\bf 1}_{\{\forall m\in[g,n]:\,|c_m(u)|\le H\}}
\prod_{m=0}^{g-1}\sum_{v=-1}^{1}{\bf 1}_{\{|c_m(u)-(m+1)v|\le H\}}. \tag{1}
\]
There are \(3^{n-2g+1}\) summands, each computable in polynomial time by the recurrence below. For \(H\le n\) and \(2g\le n\), this amounts to enumeration over \(2H-n-1\) symbols of each \(n\)-symbol vector. In particular, the exact count at height 1 is 3 in any order. At height \(H\ge 2\) it is \(2\cdot3^{H-1}\) whenever \(n\ge2H-2\).

## Proof

Use effective parameters \(a_k=s^{k-1}t_k\). This is a bijection of the ternary parameter vectors. Let \(P_d(z)\) be the characteristic polynomial of the leading \(d\times d\) submatrix, with \(P_0=1\). In expansion along the first row of \(zI-M\), the minor for column \(k\ge2\) has a triangular block of size \(k-1\) with diagonal \(-s\), followed by the trailing Toeplitz Hessenberg block. Its cofactor sign gives \(s^{k-1}\) times the trailing determinant. The first column contributes \((z-t_1)P_{d-1}\). Thus
\[
P_d=zP_{d-1}-\sum_{k=1}^d a_kP_{d-k}.
\]
This is the standard Hessenberg Toeplitz recurrence, also obtained by Chan et al. Its generating function through \(x^n\) is \(1/(1-zx+\sum_{k=1}^n a_kx^k)\). [Earlier recurrence](https://doi.org/10.1016/j.laa.2020.03.037)

Expand the denominator geometrically. A term in \([z^{n-k}]P_n\) uses \(n-k\) copies of \(zx\) and symbol blocks of total size \(k\), where a size-\(j\) block contributes \(-a_jx^j\). If \(k\) is the first index with \(a_k\ne0\), the only possible active block at that degree is one copy of \(a_k\). Its \(n-k+1\) positions give coefficient \(-(n-k+1)a_k\). Therefore every admissible assignment has \(a_1=\cdots=a_{g-1}=0\).

Any active symbol with index \(k>n-g\) has no room to occur with another active block in total size at most \(n\), including another copy of itself. Its sole contribution to \(P_n\) is the linear term \(-(n-k+1)a_k z^{n-k}\). When \(2g\le n\), the symbols indexed by \(n-g<k\le n\) thus contribute independently to degrees \(0,\ldots,g-1\). Fixing the other symbols \(u\) leaves the coefficient \(c_m(u)\) for \(m\ge g\). For \(m<g\), count the allowed values of the one independent symbol \(a_{n-m}\), multiply these counts and sum over \(u\). This gives (1).

When \(2g>n\), each nonleading coefficient originates from at most one nonzero block and has magnitude at most \(n-g+1\le H\), so all \(3^{n-g+1}\) vectors qualify. If \(n=2H-2\) with \(H\ge2\), then \(n=2g\). The sole two-block term contributes \(a_g^2\) to the constant coefficient. This coefficient has magnitude at most 2, and the other coefficients have magnitude at most \(H\), so \(N(n,H)=3^H\) also at the boundary. Subtraction gives the claimed exact-height count.

## Sharp threshold for the count \(3^H\)

The same expansion gives a test for when all \(3^H\) remaining vectors qualify for \(n\ge H\). With \(g=n-H+1\), the maximum absolute coefficient at degree \(m<n\) among vectors with the required zero prefix is
\[
\sum_{\ell=1}^{\lfloor(n-m)/g\rfloor}\binom{m+\ell}{\ell}
\binom{n-m-\ell g+\ell-1}{\ell-1}. \tag{2}
\]
The second binomial counts ordered sizes at least \(g\) for \(\ell\) blocks of total size \(n-m\), and the first counts their interleavings with the \(m\) copies of \(zx\). Taking \(a_k=-1\) for all \(g\le k\le n\) achieves this upper bound simultaneously at every degree. The leading coefficient is 1.

For \(H\ge6\), define
\[
T(r)=\max_{0\le m\le r}\left(m+1+\binom{m+2}{2}(r-m+1)\right),
\qquad r_H=\max\{r\ge0:T(r)\le H\}.
\]
The exact threshold for \(n\ge H\) is \(N(n,H)=3^H\) if and only if \(n\ge 2H-2-r_H\).

Indeed, let \(n=2H-2-r\). For \(0\le r\le r_0=\lfloor(H-2)/2\rfloor\), we have \(n<3g\), so (2) uses at most two blocks. The one-block maximum is \(H\), and the maximum at degrees with a two-block term is \(T(r)\). We have \(T(0)=2\) and \(T(r)\) strictly increases. At the endpoint \(r_0\ge2\), \(H\le2r_0+3<T(r_0)\), by taking \(m=r_0\). This proves the threshold in the two-block range. For fixed \(H\), (2) is nonincreasing as \(n\) increases, because \(n-\ell g=\ell(H-1)-(\ell-1)n\) is nonincreasing for every \(\ell\). Only degrees \(m\le H-1\) can receive a nonleading term, so this extends the failure to all smaller orders \(n\ge H\). Orders above \(2H-2\) follow from \(2g>n\).

Maximizing \(\tfrac12m^2(r-m)\) on \([0,r]\) and comparing to the nearest integer gives \(T(r)=2r^3/27+O(r^2)\). The first order with cumulative count \(3^H\) is therefore \(2H-2-(27H/2)^{1/3}+O(1)\).

## Exact check

Run python3 verify.py --verify-to 7. It computes characteristic polynomials from the actual matrices by Faddeev–LeVerrier, independently of the block recurrence. It checks all 6,558 matrices of orders 1–7 under both subdiagonal choices, recovers the height counts in Sendra's order-4 table, and checks the formula at each height through one above the maximum. Run python3 verify.py n H to compute the exact count at one height.
