# The permuted square reaches 18 from every decimal input at least 10

Let \(S\) denote decimal digit sum. Fortes defines \(Q(N)\) by squaring
\(N\), sorting the digits of \(N^2\) in descending and ascending order,
subtracting the latter decimal integer from the former, and applying
\(S\). We prove that 18 is fixed and that every integer \(N\ge 10\)
has an iterate equal to 18. This answers Conjectures 1 and 2 of
[Fortes, §5](https://doi.org/10.5281/zenodo.21500645).

## Digit sum of a sorted difference

In base \(b\ge2\), let \(a_0\le\cdots\le a_{k-1}\) be a nonconstant
list of base-\(b\) digits. Read the list in little-endian order, with
\(a_0\) in the units place. The difference between the descending and
ascending integers then has signed coefficients
\(c_i=a_i-a_{k-1-i}\). These are nondecreasing, satisfy
\(c_{k-1-i}=-c_i\), and sum to zero. Write \(m\) for the number of
negative coefficients. There are \(m\) positive coefficients, with
the negative coefficients first and any zeros in between. Thus
\(1\le m\le\lfloor k/2\rfloor\).

Ordinary subtraction sends one borrow from each of the first \(m\)
positions and from every zero position, since each zero position has
inherited a borrow. The first positive coefficient absorbs the incoming
borrow, as it is at least one. All subsequent coefficients are already
digits. This accounts for exactly \(k-m\) borrows. Each increases the
sum of coefficients by \(b-1\), because it adds \(b\) in its column
and subtracts one from the next. The resulting digits, including any
leading zeros, therefore have digit sum \((b-1)(k-m)\).
Mayne, Shapiro, and Van Cott already give the decimal digit pattern in
Equations (1) and (2) and state the same decimal digit sum in the proof
of Theorem 4.6 for the ordinary Kaprekar operation. Their problem
concerns two-cycles of that operation. Here the new use is to certify
entry for Fortes’s different, square-based iteration.
[Kaprekar two-cycles, arXiv:2608.22564v1](https://arxiv.org/abs/2608.22564)

## Repeated digits and the orbit

A decimal square of at least three digits cannot have all digits
equal. If it did, its common digit \(d\) would be in \(\{1,\ldots,9\}\).
For three digits the square would be \(111d\), and for four or more
digits it would be congruent to \(1111d\) modulo 16 because 10000
is divisible by 16. The residues of \(111\) and \(1111\) modulo 16
are 15 and 7. In either case, testing the nine possibilities for \(d\)
against the square residues \(\{0,1,4,9\}\) modulo 16 leaves only
\(d=7\). A square cannot end in 7 since squares modulo 5 are
0, 1, or 4.

For \(N\ge10\), \(N^2\) has \(k\ge3\) digits, so the digit-sum formula
gives \(Q(N)\) a positive multiple of 9 with \(Q(N)\ge18\).
For an input of \(j\ge3\) digits, the square has at most \(2j\)
digits. Fortes's valid bound for this range gives
\(Q(N)\le18j<10^{j-1}\le N\). Consequently every orbit starting at
\(N\ge10\) eventually reaches a two-digit multiple of 9 at least 18,
with the following exact transitions.

| Input | 18 | 27 | 36 | 45 | 54 | 63 | 72 | 81 | 90 | 99 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Output | 18 | 18 | 18 | 27 | 18 | 18 | 18 | 18 | 18 | 18 |

In particular, 18 is the sole limiting periodic orbit from these
starting values. The printed strict descent assertion in Fortes §13
fails at \(N=10\), where \(Q(10)=18\), and at 18 itself. The proof uses
strict descent for \(N\ge100\) and separately excludes exits to
0 and 9. The source's computational table and its descent estimate
for \(N\ge100\) give the final part of the argument. Fortes
also presents higher-exponent and mixed-exponent questions in
Conjecture 3.

## Kernel verification

The companion Lean file defines the source operation from
`Nat.digits`, `List.mergeSort`, and `Nat.ofDigits`. The theorem
`PermutedSquare.fortes_conjectures` proves the fixed point and
universal finite hitting for the actual map. The borrow
normalization, bounds, residue obstruction, corrected strict descent,
and terminal table are all checked. The exact general-base
borrow-count formula above is also given as a written explanation;
the Lean proof uses just the decimal count bounds needed for the
conjectures.

```sh
lake env lean submissions/solutions/FORM-21914/artifacts/aghilliotti-permuted-square/PermutedSquare.lean
```
