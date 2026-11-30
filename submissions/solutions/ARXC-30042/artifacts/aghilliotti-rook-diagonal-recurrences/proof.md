# Exact recurrences for rook-walk diagonals in dimensions 4 through 12

Chen and Kauers's Problem 17 asks for proofs of the recurrences conjectured by Kauers and Zeilberger for the diagonal coefficients of
\[
R_d(x_1,\ldots,x_d)=\left(1-\sum_{i=1}^d \frac{x_i}{1-x_i}\right)^{-1}.
\]
We prove all nine original recurrence equations by checking a polynomial identity for each. The verified coefficients match the authors' Mathematica supplement in dimensions 4 through 12 and the independent Maple export in dimensions 4 through 9, up to nonzero scalar. Each recurrence is unique among equations for the diagonal at its published order and degree bounds. [Chen–Kauers, §9 Problem 17](https://www.algebra.uni-linz.ac.at/people/mkauers/publications/chen16b.pdf#page=10) · [Kauers–Zeilberger, §5](https://arxiv.org/abs/1011.4671) · [Supplement index](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/rooks.html) · [Moved Mathematica supplement](http://www.algebra.uni-linz.ac.at/people/mkauers/risc-stuff/walks/)

| Dimension \(d\) | Order | Maximum degree \(\delta\) | Exact row evaluations | Rank out of \((d+1)(\delta+1)\) columns |
|---:|---:|---:|---:|---:|
| 4 | 4 | 9 | 26 | 49 / 50 |
| 5 | 5 | 18 | 44 | 113 / 114 |
| 6 | 6 | 31 | 68 | 223 / 224 |
| 7 | 7 | 50 | 100 | 407 / 408 |
| 8 | 8 | 75 | 140 | 683 / 684 |
| 9 | 9 | 108 | 190 | 1089 / 1090 |
| 10 | 10 | 149 | 250 | 1649 / 1650 |
| 11 | 11 | 200 | 322 | 2411 / 2412 |
| 12 | 12 | 261 | 406 | 3405 / 3406 |

## Factorial functional and the diagonal

Define the linear functional \(L\) on \(\mathbb Q[t]\) by \(L(t^k)=k!\). Let \(y_0=1\), and for \(n\ge1\) let
\[
y_n(t)=\sum_{j=1}^n\binom{n-1}{j-1}\frac{t^j}{j!}.
\]
Write \(a_{d,n}=[x_1^n\cdots x_d^n]R_d\). Then \(a_{d,n}=L(y_n^d)\). To see this, expand \(R_d\) geometrically. If there are \(j_i\) steps in direction \(i\), their positive lengths summing to \(n\) have \(\binom{n-1}{j_i-1}\) choices. There are \((\sum j_i)!/\prod j_i!\) orderings of the direction labels. Multiplying the counts and summing gives \(L(y_n^d)\); at \(n=0\) the empty walk gives 1.

Direct comparison of coefficients gives
\[
t y_n''+t y_n'=n y_n,\qquad
(n+1)y_{n+1}=(n+t)y_n+t y_n'.
\]
For the first identity use \(j\binom{n-1}{j}=(n-j)\binom{n-1}{j-1}\). For the second use \((n+j)\binom{n-1}{j-1}+j\binom{n-1}{j-2}=(n+1)\binom n{j-1}\). The constant terms on both sides are zero for \(n\ge1\), and \(j=n+1\) satisfies the second identity directly. Differentiating the second and using the first gives \(y'_{n+1}=y_n+y_n'\).

## A transition of dimension \(d\)

For a fixed \(n\ge1\), put \(F_j=y_n^{d-j}(y_n')^j\) and \(I_{j,k}=L(t^kF_j)\) for \(0\le j\le d\), \(k\ge0\). We omit terms with index \(j-1\) or \(j+1\) when multiplied by zero. The differential identity gives
\[
tF_j'=(d-j)tF_{j+1}+jn F_{j-1}-jtF_j.
\]
Since \(L(g')=L(g)-g(0)\) holds on each monomial, it holds for all polynomials. Applying it to \(g=t^{k+1}F_j\) yields
\[
(j+1)I_{j,k+1}-(d-j)I_{j+1,k+1}
=(k+1)I_{j,k}+jn I_{j-1,k}.
\tag{1}
\]
Applying it to \(g=y_n^d\), which vanishes at zero, gives \(dI_{1,0}=I_{0,0}\). For \(v_n=(I_{0,0},I_{2,0},\ldots,I_{d,0})^T\), formula (1) expresses each \(I_{j,k}\) as a row times \(v_n\). Compute the rows for fixed \(k+1\) in decreasing \(j\) starting at \(d\). By induction the row entries are polynomials in \(n\) of degree at most \(k\) for level \(k\).

The new state is given by
\[
(n+1)^d I_{j,0}(n+1)=(n+1)^j
\sum_{a=0}^{d-j}\sum_{b=0}^j\sum_{k=0}^{d-j-a}
\binom{d-j}{a}\binom jb\binom{d-j-a}k n^{d-j-a-k}I_{a+b,a+k}(n).
\tag{2}
\]
This expands \(L(((n+t)y_n+ty_n')^{d-j}(y_n+y_n')^j)\) and includes the factor \((n+1)^j\). Every entry has degree at most \(j+(d-j-a-k)+(a+k)=d\).

For integer implementation, set \(b_k=d((d+1)!)^k\) and store the rows of \(b_k I_{j,k}\). In (1), the successive denominators for computing rows at level \(k+1\) divide products of distinct integers from \(1,\ldots,d+1\). Therefore multiplying the previous level by another \((d+1)!\) clears all those denominators. The integer matrix \(P_d(n)\) is the scaled transition computed from these rows by (2):
\[
v_{n+1}=\frac{P_d(n)}{b_d(n+1)^d}v_n.
\tag{3}
\]
Every entry of \(P_d\) still has degree at most \(d\). Also \(a_{d,n}=e_0v_n\) with \(e_0=(1,0,\ldots,0)\).

## Reconstructing and verifying coefficient vectors

Let \(Q_k(n)=P_d(n+k-1)\cdots P_d(n)\), with \(Q_0\) the identity, and let \(D_k(n)=b_d^k\prod_{i=1}^k(n+i)^d\). By (3), \(D_k(n)a_{d,n+k}=e_0Q_k(n)v_n\) for \(n\ge1\). The \(d+1\) rows \(e_0Q_k\) are dependent over \(\mathbb Q(n)\). Their signed maximal minors give a dependency whenever one maximal minor is nonzero. In lower rank, any basis of rows and a remaining row give a dependency instead. This proves a scalar recurrence of order at most \(d\) for every positive integer \(d\). To allow \(n=0\) in this general bound, one can multiply the equation by \(n\) if needed.

For the listed dimensions the signed minors are sufficient. The reconstruction evaluates the minors at consecutive positive integers, interpolates them as polynomials, multiplies the \(k\)-th minor by \(D_k\), and cancels the common polynomial divisor and constant content. Indeed the degree of the minor excluding row \(k\) is at most \(d(d(d+1)/2-k)\), because \(e_0Q_i\) has degree at most \(di\). This gives the interpolation bound.

Independently of how the coefficient vectors were generated, the complete certificate for the identity \(\sum_{k=0}^d c_k(n)a_{d,n+k}=0\) at positive \(n\) is the polynomial identity
\[
\sum_{k=0}^d c_k(n)\frac{D_d(n)}{D_k(n)}e_0Q_k(n)=0.
\tag{4}
\]
For degree at most \(\delta\), each entry of the left-hand row has degree at most \(\delta+d^2\). Therefore its vanishing at \(\delta+d^2+1\) distinct integers proves (4). The verifier uses integer arithmetic to check every coordinate at \(1,\ldots,\delta+d^2+1\). This is an identity for all state vectors. The verifier checks \(n=0\) separately by exact expansion of \(L(y_k^d)\).

## Uniqueness at the reported order and degree

Let \(N=(d+1)(\delta+1)\). Form the \((N-1)\)-by-\(N\) matrix with row indexed by \(n\in\{1,\ldots,N-1\}\) and column indexed by \((k,j)\in\{0,\ldots,d\}\times\{0,\ldots,\delta\}\). Its entry is \(n^j a_{d,n+k}\). The recurrence polynomials form a nonzero kernel vector over \(\mathbb Q\).

The rank checker finds rank \(N-1\) over the prime field with 4093 elements. All required sequence values are at indices below 4093. Generate them starting from \(I_{j,0}(1)=(d-j)!\) since \(y_1=t\), using (3), whose denominator is a unit for these transitions. The reduction modulo 4093 therefore uses the actual integer sequence. Any nonzero minor modulo 4093 comes from a nonzero integer minor, giving rational rank \(N-1\) as well. Thus the recurrence supplied here is the unique normalized recurrence at the published bounds. Equivalently, it is the only normalized candidate fitting the first \(N-1\) tested positive offsets. Normalization makes the integer coefficients relatively prime as a collection and the leading coefficient of \(c_d\) positive.

## Reproduction

The files `rook-D.json` contain the \(d+1\) coefficient lists ordered by increasing shift. Within each list the coefficients are ordered by increasing exponent.

- Run `python3 verify.py` in this directory to check (4) in all nine dimensions and verify \(n=0\).
- Run `g++ -O3 -std=c++17 rank.cpp -o rank` followed by `python3 rank_input.py | ./rank` to check uniqueness. On machines supporting AVX2, adding `-mavx2` makes the same check faster.
- The original data are `rooks4-rec.m` through `rooks12-rec.m`, linked from the [authors' Mathematica index](http://www.algebra.uni-linz.ac.at/people/mkauers/risc-stuff/walks/). Download those files into a directory and run `python3 compare_source.py /path/to/directory` with SymPy installed. The script checks the source file hashes, reads the expressions as arithmetic, and compares all normalized coefficients. The legacy link’s redirect leads to the plain HTTP index.
- With SymPy and the [authors' Maple export](https://sites.math.rutgers.edu/~zeilberg/tokhniot/ManuelRookRecurrences), run `python3 compare_source.py ManuelRookRecurrences` to compare the six equations in that export.
- Run `python3 /path/to/reconstruct.py 4 5 6 7 8 9 10 11 12` from a temporary directory to independently regenerate normalized coefficients using the signed minors of the moment transition.
