# Three questions on generalized finite pairs

Let $H$ be a separable infinite-dimensional complex Hilbert space. In Mecheri's §4, the set $\alpha(f)$ is a $C^*$-subalgebra of $\mathcal B(H)^2$ exactly when $f=0$. A nonzero normal self-adjoint functional with $f(I)=1$ can annihilate a generalized derivation without its pair being generalized finite. Conversely, a generalized finite pair can have the sum of its two adjoint-related derivation ranges equal to all of $\mathcal B(H)$. The last two statements follow from an exact distance and range calculation for one scalar family. [Mecheri, original article, pp. 469–474](https://www.maths.tcd.ie/EMIS/journals/IJOPCM/Vol/09/IJOPCM%28vol.2.3.11.S.9%29.pdf)

## The algebra question (4.1)

For a bounded complex-linear functional $f$ on $\mathcal B(H)$, let $\alpha(f)$ consist of all pairs $(A,B)$ for which $f(AX)=f(XB)$ at every $X$. Question 4.1 asks when this set is a $C^*$-algebra. The set depends on $f$, and the pairs are its elements. It is always a norm-closed unital subalgebra. For multiplication, $(A,B),(C,D)\in\alpha(f)$ give $f(ACX)=f(CXB)=f(XBD)$.

Restrict $f$ to the compact operators, where it is represented by a trace-class operator $T$. Subtracting the resulting functional $f_n(X)=\operatorname{tr}(TX)$ leaves a functional $f_s$ that factors through the Calkin algebra. If $T\ne0$, test with finite-rank pairs. Their defining condition for $\alpha(f)$ is precisely $TA=BT$, by cyclicity of the trace and separation by rank-one test operators. The singular component vanishes on all products in this test.

If $\ker T\ne0$, take $B=0$ and a rank-one $A$ whose range is in $\ker T$ and whose adjoint range is spanned by a vector outside $\ker T$. Then $TA=0$ and $TA^*\ne0$. If $\ker T^*\ne0$, take $A=0$ and a rank-one $B$ vanishing on $\operatorname{ran}T$ with $B^*$ nonzero on $\operatorname{ran}T$. These cases exclude adjoint closure. Otherwise $T$ is injective with dense range and has polar form $T=US$ with $U$ unitary and $S=|T|$ compact positive and injective. There are distinct positive eigenvalues $\lambda,\mu$ of $S$, because a compact scalar operator on the infinite-dimensional space cannot be both nonzero and injective. Let $A$ map a unit $\mu$-eigenvector to a unit $\lambda$-eigenvector and vanish on its orthogonal complement, and put $B=(\lambda/\mu) UAU^*$. Then $TA=BT$ but $TA^*\ne B^*T$, because the adjoint equation would require $\mu=\lambda^2/\mu$.

It remains to consider $T=0$ and $f\ne0$. Write the induced bounded functional on the Calkin algebra as a linear combination of four positive functionals using the real and imaginary Jordan decompositions. The classical Calkin construction gives an uncountable family of pairwise orthogonal nonzero projections, each lifted from an infinite-rank coordinate projection on $H$. One construction indexes the fixed basis by finite binary words and uses the sets of prefixes of the infinite branches. Distinct branches have finitely many common prefixes, so distinct coordinate projections multiply to a finite-rank operator. Each positive functional is nonzero on at most countably many of those projections, since sums of finitely many orthogonal projections are bounded by $1$. Choose a coordinate projection $P$ whose class is killed by all four positive functionals. Cauchy–Schwarz for positive functionals gives $f(PY)=0$ for every $Y$. For any isometry $V$ onto $\operatorname{ran} P$, this gives $(V,0)\in\alpha(f)$. For $Y$ with $f(Y)\ne0$, $f(V^*(VY))=f(Y)\ne0$, so $(V^*,0)\notin\alpha(f)$. Thus $\alpha(f)$ is closed under adjoints only for $f=0$, when it is the whole product algebra. In particular, there are no states giving adjoint closure. [Calkin projection precedent](https://jot.theta.ro/jot/archive/1979-002-002/1979-002-002-002.pdf) [Jordan decomposition](https://bpb-us-e2.wpmucdn.com/sites.uci.edu/dist/9/3878/files/2023/10/Murphy.pdf)

## One family for Questions 4.2 and 4.3

Write $H=E\oplus E$ orthogonally with $E$ a separable infinite-dimensional complex Hilbert space, set $N=\left[\begin{smallmatrix}0&I\\0&0\end{smallmatrix}\right]$, and let $A=N$ and $B=cN$ for $c\in\mathbb C$. If $X=\left[\begin{smallmatrix}P&Q\\R&S\end{smallmatrix}\right]$, its forward derivation is
$$
\delta_{N,cN}(X)=
\begin{pmatrix}R&S-cP\\0&-cR\end{pmatrix}.
$$
The distance from the identity to the range is
$$
\inf_X \|I-\delta_{N,cN}(X)\|=\frac{|1+c|}{1+|c|}.
\tag{1}
$$
For the lower bound let $u\in E$ be a unit vector. The two diagonal compressions bound $\|u-Ru\|$ and $\|u+cRu\|$ by the original operator norm. Their weighted sum $c(u-Ru)+(u+cRu)=(1+c)u$ gives the lower bound by the triangle inequality. For the upper bound choose $X=aN^*$ so that the residual is diagonal with scalar entries $1-a$, $1+ca$. For $c=0$ take $a=1$. Otherwise put $t=|c|/(1+|c|)$ and $a=1-t(1+1/c)$. Then both diagonal entries have modulus $|1+c|/(1+|c|)$. This proves (1), including attainment of the infimum. The pair is generalized finite exactly when $c$ is a nonnegative real number.

For the second range, if $Y=\left[\begin{smallmatrix}U&V\\W&Z\end{smallmatrix}\right]$, then
$$
\delta_{N^*,\overline{c}N^*}(Y)=
\begin{pmatrix}-\overline c\,V&0\\U-\overline c\,Z&V\end{pmatrix}.
$$
The two off-diagonal entries of the sum are arbitrary. On the diagonal choose $R,V$ by solving the scalar system
$$
\begin{pmatrix}1&-\overline c\\-c&1\end{pmatrix}
\binom{R}{V}=\binom{D_0}{D_1}.
$$
Thus the joint range is the whole operator algebra for $|c|\ne1$, and is the closed proper subspace with diagonal relation $D_1=-cD_0$ for $|c|=1$.

For **Question 4.2**, take $c=-2$. If $\omega_0,\omega_1$ are the vector states at $(u,0)$ and $(0,u)$ respectively, then $f=2\omega_0-\omega_1$ is bounded, normal, self-adjoint, and $f(I)=1$. The diagonal formula gives $f(\delta_{N,-2N}(X))=0$ for all $X$. Equation (1) gives distance $1/3$, so the pair is not generalized finite. The functional has norm three, attained on the sign operator with diagonal entries $1,-1$. When the annihilator is required to be a state, the implication already follows from the source’s Theorem 2.2. Normality here is the standard rank-one trace representation of a vector state, also recalled in §3 of the source. Both operators square to zero, so the same example also refutes the statement of the source’s Theorem 3.1 for the common polynomial $z^2$. Its claimed cancellation in the displayed expansion of the Sylvester operator does not follow for noncommuting operators.

For **Question 4.3**, take $c=2$. The pair is generalized finite but its joint range is the whole algebra, disproving the proposed equivalence of (1) and (3). The reverse implication also fails at $c=-1$, where the joint range is proper yet the distance in (1) is zero. These two implications use only the printed statements (1) and (3).

Under the interpretation of the bracket in (2) as the linear span of $\delta_{C,D}(X)$ with $(C,D)$ in the $C^*$-subalgebra of $\mathcal B(H)^2$ generated by $(A,B)$ and $X\in\mathcal B(H)$, (2) and (3) are equivalent. A bounded functional annihilating both generating ranges has a norm-closed unital algebra $\alpha(f)$ containing the generating pair and its adjoint. It therefore annihilates the generated range. The converse follows by inclusion. The norm closures of the two spans coincide by Hahn–Banach.

## Relation to earlier work

The original paper gives the state characterization of generalized finiteness in Theorem 2.2 and a single vector-state example where $\alpha(f)$ fails to be closed under adjoints. Mecheri's companion article studies $P$-symmetric operator pairs and C*-algebras defined from their range closures. Mesbah, Messaoudene and Alharbi study similarity of generalized finite pairs in Theorem 3.3 using a three-block nilpotent construction. The results here classify $\alpha(f)$ for every bounded functional on the original infinite-dimensional space and give the exact distance and joint range of the two-block scalar family. [Mecheri's companion article](https://www.maths.tcd.ie/EMIS/journals/ASUO/mathematics/pdf18/Articol12.pdf) [Mesbah, Messaoudene and Alharbi](https://doi.org/10.1515/dema-2021-0037)

## Machine check and proof scope

`RangePair.lean` works with actual bounded complex-linear operators on the Hilbert direct sum, with the Hilbert norm and actual adjoint. It proves the attained least distance and the joint-range description for every complex coefficient. The instantiated counterexamples use two copies of $\ell^2(\mathbb N)$, and the signed annihilator is an explicitly given continuous linear combination of two vector functionals. The written proof uses their standard finite-rank trace representation for normality, proves the $C^*$-algebra classification in Question 4.1, and gives the Hahn–Banach argument for the stated interpretation of the bracket in Question 4.3(2).
