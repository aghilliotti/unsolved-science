# Exact interval conditions for the countable Cantor sums in Jacob’s survey

Jacob’s Section 4.2, Question 2 asks when a countable sum of scaled middle Cantor sets is an interval or a finite union of intervals. We give a necessary and sufficient condition in the original scales and contraction ratios. A geometric partition also shows that the hypotheses allow every multigeometric achievement set, including the classical Guthrie–Nymann Cantorval. [Jacob, §4.2](https://arxiv.org/pdf/2012.00813)

Write \(\alpha_i\in(0,1/2)\) for the contraction ratio, as in Jacob’s dimension formula, and \(\lambda_i>0\) for the initial diameter. Both parameters tend to zero. Let \(K_i\subset[0,\lambda_i]\) be the corresponding two-branch Cantor set, and let \(S\) consist of finite real values of sums obtained by choosing one point from each \(K_i\).

## Exact interval tests

If \(\sum_i\lambda_i=\infty\), then \(S=[0,\infty)\). Indeed \(0,\lambda_i\in K_i\). For any \(x\ge0\), select \(\lambda_i\) greedily whenever it fits the remaining target. If the limiting remainder were positive, every sufficiently small \(\lambda_i\) would be selected, contradicting the divergence of their sum.

Suppose \(L=\sum_i\lambda_i<\infty\). For each \(i\) let \(d_i=(1-\alpha_i)\lambda_i\). For a positive number \(t\), set
\[
 k_i(t)=\min\{k\ge0:d_i\alpha_i^k<t\},\qquad
 F(t)=\sum_i\lambda_i\alpha_i^{k_i(t)}.
\]
Call \(t\) a digit value if it belongs to \(\{d_i\alpha_i^j:i\ge1,\ j\ge0\}\). The exact tests are:

- \(S=[0,L]\) if and only if \(F(t)\ge t\) for every digit value \(t\).
- \(S\) is a finite union of nondegenerate closed intervals if and only if \(F(t)\ge t\) for every sufficiently small digit value \(t\).

The strict cutoff \(<t\) in the definition of \(k_i(t)\) handles repeated digits. Each individual test needs only the total span \(L\) and finitely many rows, since
\[
F(t)=L-\sum_{i:d_i\ge t}\lambda_i(1-\alpha_i^{k_i(t)}),
\]
and \(d_i\to0\). In the paper’s tail notation \(R_i=K_{i+1}+K_{i+2}+\cdots\), each diameter \(\lambda_i=\sup R_{i-1}-\sup R_i\) for summable diameters. Thus the same test can be expressed in the original tail data and contraction ratios.

Every element of \(K_i\) is uniquely specified by picking or omitting each digit of the geometric row \(d_i,d_i\alpha_i,d_i\alpha_i^2,\ldots\). The row sums to \(\lambda_i\). Thus \(S\) is the achievement set of the combined countable multiset of digits, and the sum of all digits strictly less than \(t\) is exactly \(F(t)\).

If \(F(t)<t\), a subsum less than \(t\) uses only digits strictly less than \(t\), so the open interval \((F(t),t)\) misses \(S\). Infinitely many failing digit values must tend to zero along a subsequence. Since positive digits also accumulate at zero, a finite union of intervals would have to contain a full initial interval. This proves necessity of both tests.

For sufficiency, arrange the combined multiset in nonincreasing order, which is possible because only finitely many digits exceed any fixed positive cutoff. The tail following any occurrence of a digit \(t\) contains all digits strictly less than \(t\), including every contribution to \(F(t)\). For the last occurrence of \(t\) these are all the tail digits. If the test holds at all values, every digit is therefore at most the sum of subsequent digits. Greedily fill any target in \([0,L]\) in the descending order. The remainder stays in \([0,r_n]\) after the first \(n\) choices, where \(r_n\) is the sum of the unused indices. If a digit fits, taking it leaves a remainder at most \(r_n\). If it does not fit, the remainder is smaller than that digit and hence at most \(r_n\). Because \(r_n\to0\), the greedy sum attains the target. This is the classical Kakeya interval argument. The all-term interval characterization and the eventual finite-union characterization for sorted achievement sequences are also given by Marchwicki and Miska. The cutoff formula above specializes these characterizations directly to the original row parameters and accounts for repeated digits. [Jacob, §2](https://arxiv.org/pdf/2012.00813) [Marchwicki–Miska, pp. 2–3](https://doi.org/10.1007/s00025-021-01479-2)

If the test holds for all digit values less than \(\eta\), apply this argument just to those digits, obtaining the interval \([0,F(\eta)]\). Take its translates by all subsums of the finite list of digits at least \(\eta\). Merging overlapping or touching translates gives all the interval endpoints exactly. This reconstructs the intervals from any valid cutoff and the relevant sums.

## Every multigeometric achievement set is attainable

Fix finitely many positive coefficients \(c_1,\ldots,c_m\) and \(0<q<1\). Consider all terms \(c_\ell q^p\) for \(p\ge1\) and \(1\le\ell\le m\). Every positive exponent has a unique decomposition \(p=2^i(2j+1)\) with \(i,j\ge0\). Thus for each \(\ell\) and \(i\) the exponents in one row give a geometric sequence with first term \(c_\ell q^{2^i}\) and ratio \(q^{2^{i+1}}\). Once this ratio is less than \(1/2\), the row is exactly the binary digit expansion of a homogeneous middle Cantor set with diameter
\[
 \frac{c_\ell q^{2^i}}{1-q^{2^{i+1}}}.
\]
For the finitely many rows with ratio at least \(1/2\), choose a finite step \(b\) so that the \(b\)-th power of the ratio is less than \(1/2\), and split each such row by its index modulo \(b\). This gives homogeneous middle Cantor sets for all rows. In the resulting countable list both the diameters and contraction ratios tend to zero. Each original digit occurs with exactly its original multiplicity, so the countable Minkowski sum is the original multigeometric achievement set. This constructs the Guthrie–Nymann Cantorval by using \((c_1,c_2;q)=(3,2;1/4)\), and gives ordinary Cantor sets by using a single geometric sequence with \(q<1/2\). [Jacob, §2](https://arxiv.org/pdf/2012.00813)

Every positive integer \(N\) of interval components is also possible. Take \(N-1\) equal diameter-one factors with ratio \(\rho=1/(8N)\). In the tail let the diameters be \(2^{-j-2}\) for \(j\ge1\) and the ratios be \(2^{-j-2}\). Endpoint selections already fill \([0,1/4]\), which is also the full tail sum by the diameter bound. The first digits of the initial factors give \(N\) translations by \(k(1-\rho)\), \(0\le k<N\). The remaining digits of the initial factors have combined diameter \((N-1)\rho<1/8\). Adding \([0,1/4]\) to these remaining sums gives one interval, since all translated copies overlap the original copy and the maximal remaining sum is attained. Its length is less than \(3/8\), whereas successive translations are separated by \(1-\rho\ge7/8\). There are therefore exactly \(N\) interval components.

`GeometricPartition.lean` verifies the strict cutoff gaps, the interval equivalence for sorted digits by greedy selection, and unique membership in the geometric rows. The written proof connects those results to the original scale and ratio parameters.
