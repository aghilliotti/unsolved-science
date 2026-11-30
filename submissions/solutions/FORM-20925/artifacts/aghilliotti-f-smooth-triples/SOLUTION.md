# Exactly four primitive triples give a 5-smooth value of the printed operator

Quispe Hancco et al. ask whether their four rows with 5-smooth
\(F(a,b,720)\) form the complete list, and what structure those rows
share. The list is complete. More generally, under the necessary
integrality condition for \(F\), its 5-smoothness is equivalent to
5-smoothness of both legs. The hypotenuse may have a larger prime
factor. [Version 2, Eq. (1) and §5 item 4](https://doi.org/10.5281/zenodo.21494025)

## Reduction to divisors of one constant

Up to swapping its legs, a primitive positive triple has Euclid
parameters \(m>n>0\), coprime and of opposite parity, with
\(a=(m+n)(m-n), b=2mn, c=m^2+n^2\). Its perimeter is \(s=2m(m+n)\).
Consequently the exact rational expression in the source is
\[
 F(a,b,720)=\frac{C\,n(m-n)}{m(m+n)},\qquad
 C=\frac{720^3}{36}=10\,368\,000=2^{10}3^4 5^3 .
\]

The four numbers \(m,n,m+n,m-n\) are pairwise coprime. Coprimality
for pairs involving \(m\) or \(n\) follows by subtracting one term
from the other. A divisor common to \(m+n\) and \(m-n\) divides
\(2n\), is odd, and is coprime to \(n\). It must be 1. In particular
the product \(m(m+n)\) is coprime to \(n(m-n)\). It follows that
\(F\) is a positive integer exactly when \(m(m+n)\mid C\). At any
such pair the hypotenuse satisfies
\[
 c=m^2+n^2 < m(m+n)\le C < 10^9 .
\]
This proves the completeness beyond the cutoff of the printed
enumeration, independent of any calculation with large hypotenuses.

Under this integrality condition the three numbers \(m\), \(m+n\)
and \(C/[m(m+n)]\) are divisors of \(C\). Thus \(F\) is 5-smooth
exactly if \(n\) and \(m-n\) are both 5-smooth. The factorizations of
\(a\) and \(b\) make this equivalent to both legs being 5-smooth.
All four pairwise coprime Euclid factors are then 5-smooth. Only
three primes are available, so one of the four factors must equal
1. Since \(m\) and \(m+n\) exceed 1, this gives the additional
shared structure \(n=1\) or \(m-n=1\).

## Exact results

Enumerate the divisors \(m\) of \(C\) and the divisors \(u\) of
\(C/m\), retaining \(n=u-m\) only when \(0<n<m\), \(u\) is odd,
and \(\gcd(m,n)=1\). This enumerates exactly all 29 parameter
pairs giving integral \(F\). Dividing the original numerator by
the original denominator at each such pair, and removing all
factors of 2, 3 and 5 from the quotient, leaves the following
four triples, in increasing order of the hypotenuse.

| Triple, with legs in increasing order | \((m,n)\) | \(F(a,b,720)\) |
| --- | ---: | ---: |
| \((3,4,5)\) | \((2,1)\) | \(1\,728\,000\) |
| \((5,12,13)\) | \((3,2)\) | \(1\,382\,400\) |
| \((8,15,17)\) | \((4,1)\) | \(1\,555\,200\) |
| \((9,40,41)\) | \((5,4)\) | \(921\,600\) |

These four values were already reported in the source's bounded
search. The result here proves their unbounded completeness and
identifies the structural condition. The companion paper's
classification of triples with all **three** members 5-smooth
is a different condition. [Companion paper](https://doi.org/10.5281/zenodo.19672498)

The same four triples can also be recognized from the classical
list of pairs of consecutive 5-smooth integers. For \(n=1\),
test \(m-1,m,m+1\) against the list. For \(m-n=1\), use
\((m-1,m)\) from the list and test \(2m-1\). The surviving \(m\)
are respectively \(2,4\) and \(2,3,5\), with \((2,1)\) in both
cases. Thus the four triples exhaust even the positive primitive
triples whose two legs are 5-smooth. The four all satisfy the
specific denominator test for \(720\).
[Slilaty, Proposition 3.2 (Lehmer, Table IA)](https://combinatorialpress.com/article/jcmcc/volume%20124/the-p-smooth-and-p-golden-partial-fields.pdf)

The companion Lean theorem `SmoothTriples.source_problem` states
the four cases directly for the rational formula in Eq. (1).
Euclid's parametrization, the divisor bound, the structural
equivalence, and the entire finite exclusion are checked. For the
finite check, the Lean proof first enumerates all divisors of
\(2^{10}3^4 5^3\), then excludes inadmissible pairs and verifies
explicit larger prime divisors for the nonsmooth cases. Its positive
cases prove the original rational equalities by exact arithmetic.

    lake env lean submissions/solutions/FORM-20925/artifacts/aghilliotti-f-smooth-triples/SmoothTriples.lean

Run the independent divisor replay with Python 3:

    python3 submissions/solutions/FORM-20925/artifacts/aghilliotti-f-smooth-triples/verify.py
