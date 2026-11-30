# Large zeta-function fibers in characteristic two

Katz's Challenge 2.2 asks, for fixed genus \(g\ge10\), whether fibers of the map from \(\mathbb F_q\)-isomorphism classes of curves to their Frobenius polynomials have size at most \(D_g[\mathbb F_q:\mathbb F_p]\) for a constant \(D_g\). The answer is negative in every such genus. Already in characteristic two, along a sequence of square fields, one fiber has at least \(c_g q^{d_g}\) elements for a constant \(c_g>0\) and an integer \(d_g\ge1\). These fibers contain that many geometrically distinct curves. [Katz, Challenge 2.2](https://web.math.princeton.edu/~nmk/k-curves_15.pdf)

## A positive-dimensional source of curves

Van der Geer and van der Vlugt's Proposition 4.4 gives a positive-dimensional locus of supersingular genus-\(g\) curves in characteristic two for every \(g\ge2\). In their notation write the binary expansion in maximal runs as
\[
 g=\sum_{i=1}^{t}2^{s_i}(1+2+\cdots+2^{r_i}),
 \qquad s_i\ge s_{i-1}+r_{i-1}+2\quad(i>1),
\]
and define \(u_i=s_i+1-\sum_{j<i}(r_j+1)\). The lower bound on dimension is \(\sum_i(r_i+1)u_i-1\). Since \(u_1\ge1\) and \(u_{i+1}\ge u_i+1\), this bound is positive for \(t\ge2\). For \(t=1\), at least one of \(s_1,r_1\) is positive when \(g\ge2\), so the bound is again positive. The existence and dimension statement about supersingular curves is prior work. [Van der Geer–van der Vlugt, Proposition 4.4](https://arxiv.org/abs/alg-geom/9404007)

Choose a positive-dimensional geometrically irreducible locally closed subvariety \(V\) of the supersingular locus in the coarse moduli space \(M_g\) in characteristic two. Such a subvariety can also be taken as an open subset of the closure of a component of the constructible image of their family. All the data descend to a finite field \(\mathbb F_{2^a}\) for some \(a\ge1\). Write \(d_g=\dim V\). Lang–Weil on the square extensions \(q=2^{2am}\) gives \(|V(\mathbb F_q)|\gg_g q^{d_g}\) as \(m\to\infty\). Here \(V\) is chosen once for each \(g\). [Lang–Weil](https://doi.org/10.2307/2372655)

Each point counted by \(V(\mathbb F_q)\) is a Frobenius-stable geometric isomorphism class, and every such class is represented by a curve over \(\mathbb F_q\). To see this directly, take a model \(C\) over a finite extension and an isomorphism \(\phi\) from its \(q\)-Frobenius twist to \(C\). Choose \(b\) so that both are defined over \(\mathbb F_{q^b}\). The composition of \(\phi\) and its successive Frobenius twists over \(b\) steps is an automorphism \(h\) of \(C\) over \(\mathbb F_{q^b}\). Since \(g\ge2\), \(h\) has finite order \(e\). Repeating over \(be\) steps gives the identity, because the model and \(\phi\) repeat after \(b\) twists. This is a descent datum for the cyclic extension \(\mathbb F_{q^{be}}/\mathbb F_q\). Effective Galois descent yields an \(\mathbb F_q\)-curve in the class. Different moduli points represent geometrically nonisomorphic curves.

## Uniformly few polynomials

Write the zeta numerator of any chosen curve over \(\mathbb F_q\) as
\[
 L_C(T)=\prod_{j=1}^{2g}(1-\alpha_j T)=\sum_{i=0}^{2g} c_iT^i,\qquad c_i\in\mathbb Z.
\]
Each complex absolute value \(|\alpha_j|\) is \(\sqrt q\). Each 2-adic valuation of the roots is \(\tfrac12\log_2 q=am\), since the curve is supersingular. The elementary symmetric expressions for the coefficients give
\[
 |c_i|\le \binom{2g}{i}q^{i/2},
 \qquad q^{i/2}=2^{ami}\mid c_i.
\]
Thus the integer vector with entries \(c_i/q^{i/2}\) belongs to a set of cardinality at most
\[
 B_g=\prod_{i=1}^{2g}\left(2\binom{2g}{i}+1\right).
\]
This is independent of \(q\). Pigeonholing the curves over these at most \(B_g\) polynomials gives a fiber of size \(\gg_g q^{d_g}\). Since \([\mathbb F_q:\mathbb F_2]=\log_2 q\), the proposed bound fails. The disproof concerns the characteristic-two tower. Maisner and Nart previously computed exact sizes for zeta-function fibers of supersingular curves in genus two. The argument here applies to every fixed genus in the challenge and gives polynomial growth in the field size. [Maisner–Nart, Sections 4–5](https://doi.org/10.4153/CJM-2007-016-6)

## An explicit pair in genus 16

Consider the smooth projective models of \(y^2+y=x^{33}\) and \(y^2+y=x^{33}+x^3\). Their genera are 16. Van der Geer and van der Vlugt's Proposition 4.1 classifies geometric isomorphism in this family by simultaneous scaling of the coefficients of \(x^{2^i+1}\) for \(i\ge1\). In particular, scaling preserves whether the cubic coefficient is zero, so the two curves are geometrically nonisomorphic. [Van der Geer–van der Vlugt, Propositions 1.3 and 4.1](https://arxiv.org/abs/alg-geom/9404007)

The exact checker recovers both zeta numerators over \(\mathbb F_2\) using the first 16 point counts, Newton's identities, and the genus-16 reciprocal symmetry. It counts the points over each extension by enumerating the \(x\)-coordinate and checking the absolute trace of the right side, then adds the unique point at infinity. Each factor in the resulting factorizations divides \(2^{60}T^{120}-1\). Thus for every reciprocal root \(\alpha\) of either numerator, \(\alpha^{120}=2^{60}\). After base change to \(\mathbb F_{2^{120}}\), both numerators equal \((1-2^{60}T)^{32}\). Run `python3 verify.py` to reproduce this finite example.
