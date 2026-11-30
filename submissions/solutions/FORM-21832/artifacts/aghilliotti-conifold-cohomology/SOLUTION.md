# Question 22: a missing endomorphism cohomology dimension on the resolved conifold

Let $W=\operatorname{Tot}(\mathcal O_{\mathbf P^1}(-1)^{\oplus 2})$. Question 22 of Ballico, Gasparim and Rubilar follows their citation to the sharp bounds of Gasparim–Köppe for rank-two bundles with $c_1=0$ and a prescribed splitting type $j$. In that setting the answer is **no**. At splitting type 2 the exact set of values of $h^1(W,\operatorname{End}E)$ is
\[
\{6,7,9,10\}.
\]
Their cited bounds are $6\le h^1\le 10$. In fact 8 cannot occur for any splitting type in this rank and Chern class. If the last sentence of Question 22 is read literally with unrestricted rank, the answer is **yes**. Both claims concern holomorphic bundles and complex cohomology. [Question 22, p. 423](https://www.scielo.cl/pdf/proy/v41n2/0716-0917-proy-41-02-403.pdf) · [Theorem 5.3, p. 63](https://www.journalofsing.org/volume2/Gasparim-Koeppe.pdf)

## Reduction to a finite Čech calculation

Write $\mathcal O(k)$ for the pullback from the zero section $C=\mathbf P^1$, and $I$ for its ideal. By Gasparim–Köppe, p. 59, (3.4), the rank-two holomorphic bundles in question are algebraic extensions of $B=\mathcal O(j)$ by $A=\mathcal O(-j)$. The extension class becomes zero on $C$: the exact sequence on the zero section has middle term $\mathcal O(-j)\oplus\mathcal O(j)$, and its surjection to $\mathcal O(j)$ must restrict to a nonzero scalar on the $\mathcal O(j)$ summand for $j>0$, since otherwise a positive-degree section would have to be nowhere zero. For $j=0$ the corresponding Ext group on $C$ is zero. [Gasparim–Köppe (2010), §3](https://www.journalofsing.org/volume2/Gasparim-Koeppe.pdf) · [Amilburu–Barmeier–Callander–Gasparim, Remark 2.3](https://mc.sbm.org.br/wp-content/uploads/sites/15/2021/08/41-1.pdf)

Let $W\to X=\{x_1x_4-x_2x_3=0\}\subset\mathbf A^4$ be the small resolution, with projection $f$ projective, an isomorphism off the vertex, and contracting $C$. The proper coherent analytification theorem identifies its algebraic higher direct images with the analytic ones. The higher direct image $R^1f_\ast\operatorname{End}E$ is supported at the vertex. Its finite-length global section space has the same dimension after analytification, and the two Leray spectral sequences collapse in positive base degree by affineness of $X$ and Cartan B on $X^{\mathrm{an}}$. [Gasparim–Köppe, §5 diagram (5.1)](https://www.journalofsing.org/volume2/Gasparim-Koeppe.pdf) · [SGA 1, Exposé XII, Théorème 4.2](https://jcreinhold.github.io/sga/i/12-algebraic-and-analytic-geometry.html)

Take $j=2$ and set $L=\operatorname{Hom}(B,A)=\mathcal O(-4)$. Endomorphisms preserving $A$ form the subsheaf $F$. The two exact sequences are
\[
0\longrightarrow L\longrightarrow F\longrightarrow\mathcal O^2\longrightarrow0,
\qquad
0\longrightarrow F\longrightarrow\operatorname{End}E\longrightarrow L^{-1}\longrightarrow0.
\]
The same filtration after tensoring with $I^3$ has pieces $I^3\otimes\mathcal O(d)$ for $d=-4,0,0,4$. The projection $W\to\mathbf P^1$ is affine and pushes each piece forward to $\bigoplus_{s\ge3}\mathcal O(d+s)^{s+1}$. Its $H^1$ and $H^2$ vanish by line-bundle cohomology on $\mathbf P^1$ and the two affine-chart Čech cover. Thus $H^1(\operatorname{End}E)\simeq H^1(\operatorname{End}E|_{C_2})$ for $C_2=(C,\mathcal O_W/I^3)$. Each term of the filtration is locally free, so both displayed sequences remain exact on $C_2$.

## Exact ranks on the second neighborhood

Use $U$-coordinates $(z,u,v)$ and $V$-coordinates $(z^{-1},zu,zv)$. For $\mathcal O(d)$ the $V$-frame is $z^d$ times the $U$-frame. For a monomial of fiber degree $s$, an overlap monomial survives in $H^1(\mathcal O(d)|_{C_2})$ precisely for $z$-exponents $s+d<k<0$. For $L$, the dimension by degree $0,1,2$ is $3,4,3$. Both $\mathcal O|_{C_2}$ and $L^{-1}|_{C_2}$ have zero $H^1$.

An extension has gluing matrix $(1+pN)\operatorname{diag}(z^{-2},z^2)$, where $N$ is the upper off-diagonal matrix unit. Choose the extension representative $p=p_1+p_2$ supported at the surviving exponents, with no degree-zero part. Write
\[
p_1=z^{-2}A_1+z^{-1}B_1,\qquad p_2=z^{-1}Q_2,
\]
where $A_1,B_1$ are linear forms in $u,v$, and $Q_2$ is quadratic. Every such $p$ gives a global algebraic bundle by the same gluing. With the split transition already applied, conjugation by $1+pN$ sends entries $(a,b;c,d)$ to $(a+pc,b+p(d-a)-p^2c;c,d-pc)$.

For the first sequence the connecting map on a pair of diagonal global sections is multiplication by $p$ on their difference. Its image in $H^1(L)$ is spanned by the vector $p_1+p_2$ and, in fiber degree two alone, by
\[
z^{-1}\big(A_1\langle u,v\rangle+B_1\langle u,v\rangle\big).
\]
Indeed in degree one a global section of $\mathcal O|_{C_2}$ has the form $H_1+zK_1$ for two linear forms, which contributes $B_1 H_1+A_1 K_1$ at $z^{-1}$. Higher-degree terms multiply to zero. On $C_2$ this describes $H^1(F)$ as the quotient of $H^1(L)$ by the displayed image.

The second sequence gives no further loss in dimension. To see this, lift a global section $c$ of $L^{-1}|_{C_2}$ to a lower off-diagonal entry in both charts. Split the Laurent polynomial $pc$ into $(pc)_+ +(pc)_-$ at $z$-exponent zero. The $U$-diagonal entries can be chosen as $((pc)_+,-(pc)_+)$ and the already split $V$-diagonal entries as $(-(pc)_-,(pc)_-)$, since these regular entries have diagonal mismatch zero. The upper obstruction is then represented by $p((pc)_--(pc)_+)$. It has no terms of fiber degree zero or one. At degree two only $p_1,c|_{C}$ can contribute, and all $z$-exponents of $p_1(pc)_-$ are at most $-2$, so the obstruction is $-[z^{-1}]p_1^2(c|_C)$ times $z^{-1}$. It is a linear combination of $z^{-1}A_1^2,z^{-1}A_1B_1,z^{-1}B_1^2$, already in the first connecting image. Hence $H^1(F)\cong H^1(\operatorname{End}E|_{C_2})$.

If $p_1\neq0$, the vector $p_1+p_2$ contributes one dimension independent of the degree-two subspace. If $A_1,B_1$ are proportional, their products span a two-dimensional subspace, because multiplication by a fixed nonzero linear form is injective. If they are independent, their products span all three quadratic dimensions. The resulting heights are 7 and 6 respectively. If $p_1=0$, only $p_2$ can remove a dimension, giving 9 when nonzero and 10 when zero. Examples are respectively $p=z^{-1}u$, $p=z^{-2}u+z^{-1}v$, $p=z^{-1}u^2$ and $p=0$.

## Scope and prior results

For $j=0,1$, Gasparim–Köppe's bounds give values 0 and 1 respectively. For $j\ge3$ their lower bound is at least 17. Thus varying the splitting type still cannot realize 8 for rank two and $c_1=0$. If rank is unrestricted, $\mathcal O(-1)\oplus\mathcal O(1)^{\oplus n}$ has $H^1(\operatorname{End}E)$ of dimension exactly $n$: only the $n$ copies of $\mathcal O(-2)$ contribute, each in fiber degree zero. The trivial line realizes zero. The unrestricted-rank construction allows arbitrary first Chern class.

Gasparim–Köppe supply the extension description and sharp endpoints. Köppe’s dissertation, Proposition 3.28, gives the seven-parameter transition model, and Table 3.4 records examples attaining all four attained values. The same section discusses an upper bound on a generic set. The calculation here classifies the dimension for every linear and quadratic extension tensor, which excludes 8 on the entire splitting-type-two family. [Köppe, Dissertation §3.6.1, pp. 74–79](https://era.ed.ac.uk/server/api/core/bitstreams/692c88df-b11d-48b9-a051-671dd69778c8/content)

Ben-Bassat–Gasparim use the analogous Hom filtration and connecting maps in their treatment of bundles on local surfaces. Ballico–Gasparim's earlier result on gaps concerns $h^0(X,E)\neq r-1$ for reflexive sheaves on projective $X$ trivialized along an ample divisor. [Ben-Bassat–Gasparim, Appendix B](https://arxiv.org/abs/1110.0104) · [Ballico–Gasparim (2011), Theorem 1](https://sitios.ucn.cl/~etgasparim/Sjgsp.pdf)

## Reproduction

The Lean file `Conifold.lean` proves the exact rank calculation over every field, the containment of all quadratic corrections in the diagonal connecting image, the four realizing tensors, and the arithmetic exclusion of 8 at every other splitting type under Theorem 5.3's bounds. The geometric reduction above identifies these linear maps with the connecting maps for holomorphic bundles.

The independent `verify_cech.py` directly computes the two-chart Čech quotient over the rationals for the four displayed gluing matrices and an additional rank-one example with a nonzero quadratic term. It removes the nonnegative powers using the \(U\) chart and computes the span of conjugated \(V\)-chart matrix units by exact rational elimination. The exponent cutoff is exact because every sufficiently negative monomial is already a split \(V\)-column, and conjugation changes it only by terms of smaller exponent and greater fiber degree. The two cutoffs used by the script agree on all five dimensions.
