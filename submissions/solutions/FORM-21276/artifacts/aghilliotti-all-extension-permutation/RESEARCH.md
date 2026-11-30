# Recognizing permutation polynomials over every finite extension

A polynomial $f\in\mathbb F_q[X_1,\ldots,X_n]$ is a permutation polynomial in the multivariate sense if each value is assumed the same number of times. Niederreiter asked which polynomials have this property over every finite extension. The two results below give explicit coefficient equations in arbitrary dimension and a structural description over the original field in two variables.

## A finite coefficient criterion in any dimension

Suppose $n\ge1$ and $\deg f\le D$, with $D\ge1$. Set $B=(D+1)^{2n}+1$. For $1\le m\le B$, put $Q=q^m$. Let $M_{f,Q}$ be the matrix of multiplication by $f$ on the monomial basis $X_1^{a_1}\cdots X_n^{a_n}$, $0\le a_i<Q$, of
$$
\mathbb F_q[X_1,\ldots,X_n]/(X_1^Q-X_1,\ldots,X_n^Q-X_n).
$$
In each variable a positive exponent $e$ reduces to $1+(e-1)\bmod(Q-1)$.

The all-extension permutation property holds exactly when
$$
\det(TI-M_{f,Q})=T^{Q^n}-T^{Q^{n-1}}\quad (m=1,\ldots,B).
$$
Every matrix entry and every coefficient of both sides belongs to the original field. Thus the identities give a finite explicit list of coefficient equations depending only on $q,n,D$. The matrix sizes are $Q^n$, so the criterion is intended as an exact recognition theorem.

After extending scalars to $\mathbb F_Q$, the quotient algebra is a direct product of copies of $\mathbb F_Q$, indexed by $\mathbb F_Q^n$. This is the Chinese remainder theorem in each variable, since $X^Q-X$ splits into distinct linear factors. If $N_t$ is the number of inputs mapping to $t$, the characteristic polynomial becomes $\prod_{t\in\mathbb F_Q}(T-t)^{N_t}$. Unique factorization gives exactly $N_t=Q^{n-1}$ for each $t$, because $(T^Q-T)^{Q^{n-1}}=T^{Q^n}-T^{Q^{n-1}}$ in characteristic $p$. The coefficients therefore detect exact integer multiplicities, including multiples of $p$.

The uniform truncation uses the affine hypersurface
$$
X_f=\{(x,y): f(x)=f(y)\}\subset\mathbb A^{2n}.
$$
For every $Q=q^m$, counting the equal-value pairs and using $\sum_tN_t=Q^n$ gives
$$
\#X_f(\mathbb F_Q)-Q^{2n-1}
 =\sum_{t\in\mathbb F_Q}(N_t-Q^{n-1})^2.
$$
One point count therefore detects the whole value distribution. Balance over all extensions is equivalent to $Z(X_f,T)=(1-q^{2n-1}T)^{-1}$.

For nonconstant $f$ the polynomial $f(x)-f(y)$ is nonzero and cuts out a set-theoretic complete intersection of codimension one. Passing to reduction preserves points and étale cohomology. [Wan–Zhang, Theorem 1.2.2](https://arxiv.org/pdf/2501.12623v1#page=4) gives $\sum_i\dim H_c^i(X_{f,\overline{\mathbb F}_q},\mathbb Q_\ell)\le (D+1)^{2n}$ for $\ell\ne p$. By the Grothendieck trace formula the difference in the point counts is a signed sum of powers of at most $B$ Frobenius eigenvalues, including the subtracted affine term $q^{m(2n-1)}$. The trace of a matrix power is the sum of the corresponding powers of its eigenvalues with algebraic multiplicity.

A sequence $a_m=\sum_{j=1}^s c_j\lambda_j^m$ that vanishes for $m=1,\ldots,s$ vanishes for every positive $m$. For the proof, induct on $s$. The sequence $a_{m+1}-\lambda_1a_m$ has at most $s-1$ terms and its first $s-1$ values vanish. By induction it vanishes everywhere, and $a_1=0$ now forces every $a_m=0$. This argument allows repeated eigenvalues. Taking $s\le B$ proves the finite criterion. A constant polynomial fails already over the base field.

For example, the exact determinant computation for $X^3$ in two variables over $\mathbb F_2$ passes $m=1$, fails $m=2$, and passes $m=3$. The cusp polynomial $X^2+Y^3$ passes every extension, since squaring is bijective over each finite field of characteristic two.

## The geometric condition for two variables

For nonconstant $f\in\mathbb F_q[X,Y]$, the all-extension property is equivalent to the following condition on every reduced geometric fibre. The fibre is integral, its smooth projective normalization has genus zero, exactly one geometric point lies at infinity in that normalization, and each affine point has one geometric branch. Equivalently, affine normalization is a finite universal homeomorphism from the affine line.

Fix a value $t$ in the algebraic closure, and a finite field $K$ containing it. Balance gives $\#C_t(K_m)=|K|^m$ in every extension $K_m$ of $K$. Enlarge $K$ so all geometric components, points at infinity of their normalizations, singular points and singular branches are defined over the base. There are finitely many such data. The reduced plane fibre has pure dimension one. The smooth projective normalization of each component contributes $|K|^m+O(|K|^{m/2})$ points by the Weil bound. Removing points at infinity and identifying branches changes the counts by a bounded amount. Thus there is exactly one geometric component.

Let $g$ be its genus, $b\ge1$ the number of normalized points at infinity, and $e=\sum_P(\#\nu^{-1}(P)-1)\ge0$, summing over the affine singular points. The inequality $b\ge1$ follows because a positive-dimensional affine curve is not proper. With all branches split over $K$ the exact count is
$$
\#C_t(K_m)=|K|^m+1-b-e-\sum_{i=1}^{2g}\alpha_i^m,
$$
where $|\alpha_i|=|K|^{1/2}>1$ for the Frobenius eigenvalues in the smooth projective genus term. Balance forces this power sum to be constant. Group repeated eigenvalues and include the eigenvalue $1$ for the constant. The matrix $(\lambda_j^m)_{1\le m,j\le s}$ of the resulting distinct nonzero eigenvalues is invertible by the Vandermonde formula: its determinant is, up to sign, $(\prod_j\lambda_j)\prod_{i<j}(\lambda_j-\lambda_i)$. Thus all coefficients vanish. Every repeated eigenvalue in the genus term has strictly positive multiplicity and differs from $1$, proving $g=0$ and $b+e=1$. Hence $b=1,e=0$.

Conversely, let all reduced geometric fibres have the stated properties. For each rational value in any finite extension, the unique geometric point at infinity is Frobenius-stable and hence rational. A smooth projective geometrically integral genus-zero curve with a rational point is a projective line. Its affine part has precisely the field cardinality in rational points. The unique geometric preimage of any rational affine point of the original fibre is also rational. Thus normalization gives the same rational point count for the fibre.

## The bivariate structural classification

Let $p=\operatorname{char}\mathbb F_q$. A bivariate polynomial has the all-extension permutation property exactly when there are $g\in\mathbb F_q[X,Y]$ and $e\ge0$ with
$$
\mathbb F_q[X^{p^e},Y^{p^e}]
 \subseteq \mathbb F_q[f,g]
 \subseteq \mathbb F_q[X,Y].
$$
Equivalently, $f$ is the first coordinate of a finite surjective radicial polynomial map of the affine plane over the original field. Such a map gives a bijection on pairs over every finite extension.

First work over $k=\overline{\mathbb F_q}$. Write $f=h^{p^a}$ for the maximal common Frobenius power, so $h\notin k[X,Y]^p$. The reduced geometric fibres of $f$ and $h$ are the same after relabeling by the $p^a$-power bijection. A repeated factor of $h-t$ divides a nonzero partial derivative of $h$. Distinct fibres have no common factor. Hence all but finitely many $h-t$ are reduced and define irreducible rational curves with one place at infinity. [Daigle, Theorem 1.12](https://ir.library.osaka-u.ac.jp/repo/ouka/all/57683/ojm52_01_139.pdf#page=6), recalling his 1996 theorem [*On pencils of polynomial curves*](https://doi.org/10.1016/0022-4049(96)00123-5), gives $k[X^{p^j},Y^{p^j}]\subseteq k[h,u]$ for some polynomial $u$ and $j$. Raising to $p^a$-powers restores the corresponding inclusion for $f$.

Such an inclusion implies algebraic independence of $f,g$ by transcendence degree and finiteness since both $X,Y$ are integral over $k[f,g]$. The map is radicial because a common Frobenius power of every element of the larger ring belongs to the smaller ring. Integrality gives surjectivity. Conversely, a finite surjective radicial inclusion of these polynomial rings contains sufficiently high Frobenius powers of $X,Y$. Indeed, this holds in the fraction fields by finite pure inseparability, and the required powers are integral over the smaller integrally closed polynomial ring.

We record the normalization consequence of this map. Base change by any closed line $f=t$, then take reduction. The resulting integral affine curve $C$ is finite radicial over $k[g]\cong k[T]$. Its function field $L$ sits between $k(T)$ and $k(T^{1/p^j})$ for some $j$, so it is rational by Lüroth's theorem. Its smooth projective normalization has one point over infinity, by uniqueness of extension of valuations in a purely inseparable extension. The affine normalization is the integral closure of $k[T]$ in $L$. This closure is radicial over $k[T]$, since high Frobenius powers of integral elements lie in $k(T)$ and then in $k[T]$ by integrally closedness. Thus both $C$ and its normalization have exactly one point over each affine target point, and $C$ has only one branch at each point. The same normalization argument applies to an integral geometric generic fibre over an algebraically closed field.

### Descent to the original field

It suffices to descend after stripping the common Frobenius power of $f$, since a finite field is perfect and the same powers restore the inclusion. Assume $f\notin k[X,Y]^p$. Choose a finite extension $L_0/\mathbb F_q$ containing the coefficients of a complement $g$ over $k$. Each coefficientwise Galois conjugate $g'$ of $g$ is again a complement of the same generic degree. We claim
$$
g'=a g+b(f),\qquad a\in L_0^\times,\quad b\in L_0[T].
$$

Let $K=k(f)$. The geometric generic fibre of $f$ over an algebraic closure of $K$ is topologically irreducible by base change of the universal homeomorphism. It is also reduced. A repeated factor of $f(X,Y)-T$, with $T$ transcendental over $k$, would divide a nonzero partial derivative of $f$. Each irreducible factor of that derivative over algebraically closed $k$ remains irreducible after base change. In the quotient by such a factor the image of $f$ is either a scalar in $k$, which differs from $T$, or is linearly independent from $1$ over $k$, which persists after scalar extension. Thus the factor cannot divide $f-T$.

On the normalization of this integral geometric generic fibre, an affine line, $g,g'$ are finite radicial maps to an affine line. The degrees of the two maps are equal. Conjugation preserves degree over $K$, base change preserves the finite free module rank over $K[g]$ or $K[g']$, and normalization preserves the function fields. Here freeness follows because a finite torsion-free module over either of those polynomial rings over $K$ is free. In the common normalized coordinate $z$, the two functions therefore are $a_i z^{p^r}+b_i$ with the same $r$. Indeed, strip common Frobenius powers from a radicial univariate polynomial. If the remaining separable polynomial had degree greater than one, a general fibre would have more than one point.

It follows that $1,g,g'$ are linearly dependent over the algebraic closure of $K$, hence over $K$ by scalar extension of vector spaces. Write $g'=A(f)g+B(f)$ with $A,B\in k(T)$, and choose a common denominator $c$ with relatively prime triple of numerator and denominator polynomials $a_1,b_1,c$. If $c(\lambda)=0$, reduce $c(f)g'=a_1(f)g+b_1(f)$ on the reduced fibre $f=\lambda$. Then $a_1(\lambda)g+b_1(\lambda)=0$, so the surjectivity of $g$ on the fibre forces both coefficients to vanish, a contradiction. Therefore $A,B$ are polynomials. A zero of $A$ would make $g'$ constant on a fibre, also impossible. Thus $A=a\in k^\times$. Uniqueness of the affine expression shows its coefficients are fixed by every automorphism of $k$ fixing $L_0$, so they lie in $L_0$.

Let $\sigma$ generate $\operatorname{Gal}(L_0/\mathbb F_q)$. Applying the relation to $g'=\sigma g$ and iterating gives $N(a)=1$. Multiplicative Hilbert 90 gives $v\in L_0^\times$ with $\sigma(v)a=v$. Then $h=v g$ satisfies $\sigma(h)=h+c(f)$ for $c\in L_0[T]$. Iterating now gives coefficientwise $\operatorname{Tr} c=0$. The image of $\sigma-1$ on $L_0$ equals the trace-zero subspace, by containment and dimension. Choose a polynomial $w$ coefficientwise with $\sigma(w)-w=-c$. The polynomial $g_0=h+w(f)$ is fixed by $\sigma$, so it has coefficients in $\mathbb F_q$, and $k[f,g_0]=k[f,g]$.

Finally, the pure-power inclusion descends by uniqueness of expression in the algebraically independent generators $f,g_0$. Coefficientwise Frobenius fixes $X^{p^e},Y^{p^e},f,g_0$, so each coefficient of each expression for $X^{p^e},Y^{p^e}$ in $f,g_0$ lies in $\mathbb F_q$. Restoring the initially stripped Frobenius power completes the argument. Conversely, an inclusion over $\mathbb F_q$ gives a finite universal homeomorphism over that field. Each geometric point has a unique preimage, which is rational whenever the point is rational. The resulting bijection on pairs makes every first-coordinate fibre have exactly the field cardinality.

The same argument gives a uniqueness statement for Frobenius-primitive $f$. Any two companions $g_1,g_2$ of the same generic degree differ by $g_2=a g_1+b(f)$ for a nonzero base-field scalar $a$ and a base-field polynomial $b$. The proof of the affine relation above uses only equality of generic degrees, and uniqueness of its coefficients gives descent when both inputs are defined over the base field. If $g_1$ has generic degree $p^r$ and $g_2$ has degree $p^{r+j}$, apply the same argument to $g_1^{p^j}$ and $g_2$. Thus a companion of least generic degree determines all others by a Frobenius power followed by this affine change.

The companion can be constructed by exact search after the positive finite determinant test. Enumerate $g,e,A,B$ over the original field and check $A(f,g)=X^{p^e}$, $B(f,g)=Y^{p^e}$ as polynomial identities. The theorem guarantees termination. For $f=X^2+Y^3$ in characteristic two, take $g=Y$, $A(U,V)=U+V^3$, $B(U,V)=V^2$, and $e=1$. The family $X^p+Y^{p+1}$ is Daigle's Example 1.16. Its cuspidal fibre shows why ordinary coordinates would give a strictly smaller class.

## Prior work and verification

[Zhang's 2003 abstract](https://doi.org/10.1016/S1071-5797(02)00008-4) states the all-extension question. [The zbMATH review](https://portal.mardi4nfdi.de/wiki/On_an_open_problem_of_Niederreiter) records the restrictions $\gcd(f_X,f_Y)=1$ and $p\nmid\deg f$ in his bivariate result. The full printed proof was unavailable for a direct method comparison. Its bibliography includes Wan's work on Dwork's unit-root zeta functions. [Xiong's 2008 thesis abstract](https://www.globethesis.com/?t=2120360242963908) retains relatively prime partial derivatives and replaces the total-degree restriction by a restriction on $\gcd(\deg_X f,\deg_Y f)$. Daigle's cited theorem supplies the algebraic statement about pencils over an algebraic closure. The arithmetic identification and finite-field companion descent are given above.

Gong and Yu's [Section 5](https://doi.org/10.1080/00927870701864163) uses the same scalar-fibre definition in Definition 5.1. Lemma 5.6 proves that ordinary coordinates have the all-extension property. Proposition 5.7 credits Lidl and Niederreiter for the univariate classification. Their alternative proof of Theorem 1.3 assumes that all linear combinations of the coordinate pair are ordinary coordinates and then uses the univariate classification on slices. The bivariate criterion above assumes only the scalar all-extension property. Daigle's [related arbitrary-field theorem](https://doi.org/10.1090/S0002-9939-96-03377-1) deduces a $p$-generator from a generic $p$-line over the ground rational function field. The argument above starts instead with the exact finite-field point counts and gives explicit Galois descent and companion uniqueness.

Moment counts of self-fibre products and equality testing of bounded-degree zeta functions are established tools. Fried's *Handbook of Finite Fields*, §9.7, uses self-fibre products in univariate exceptionality. Wan–Zhang supplies the rank bound. The new application is the all-extension balance criterion with explicit coefficient equations.

The Lean file checks the signed-power truncation, integer variance, linear-factor multiplicities and split matrix criterion. The geometric trace and matrix splitting enter its theorem as explicit premises, established in writing via the cited cohomology theorem and the Chinese remainder theorem. Lean also checks that the two Frobenius recovery identities imply balance over a finite field. The necessity of the companion and its descent are written proofs. The example script computes the characteristic polynomials exactly over the base field.
