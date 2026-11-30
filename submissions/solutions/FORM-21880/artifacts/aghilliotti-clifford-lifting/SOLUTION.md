# Lifting an ordered Clifford polynomial factorization

Li, Scharler and Schröcker ask in §6.5 for criteria that ensure solvability of the linear system obtained by lifting a given ordered primal factorization. This is ansatz (7) in [arXiv v1](https://arxiv.org/pdf/1803.06194v1) and (11) in [arXiv v6](https://arxiv.org/pdf/1803.06194v6). The following criterion describes exactly when **every** dual part lifts uniquely, and the subsequent recursive test decides compatibility for an individual dual part even when some of the operators are singular.

## Algebra and coefficient convention

Let \(A=\operatorname{Cl}(p,q,0)\) and let \(\sigma\) be its grade automorphism, which acts as \((-1)^r\) on grade \(r\). In \(\operatorname{Cl}(p,q,1)\), write coefficients as \(u+v\varepsilon\), where the null generator is placed on the right. The defining Clifford relations give \(\varepsilon^2=0\) and \(\varepsilon u=\sigma(u)\varepsilon\). Both coefficient spaces have dimension \(d=2^{p+q}\). The algebraic argument below works for any finite-dimensional real unital algebra with such a square-zero extension by an automorphism, including the usual central dual numbers over the quaternions, where \(\sigma=\mathrm{id}\).

The indeterminate \(t\) commutes with the coefficients. Fix elements \(a_1,\ldots,a_n\in A\) and put \(F_i=t-a_i\) and \(P_j=F_1\cdots F_j\), with \(P_0=1\). The problem is to construct \(b_i\in A\) such that
\[
 P_n+B\varepsilon=\prod_{i=1}^n(F_i+b_i\varepsilon),\qquad \deg B<n.
\]
The plus sign means our \(b_i\varepsilon\) is the negative of the correction in the paper's ansatz. Counting the full ordered Clifford basis gives \(nd\) real unknowns and \(nd\) coefficient equations. Since two null factors multiply to zero, the coefficient of \(\varepsilon\) in this product is the linear map
\[
 T_n(b)=\sum_{i=1}^nP_{i-1}b_i\prod_{j=i+1}^n(t-\sigma(a_j)).
\]
It takes \(A^n\) to the space \(A[t]_{<n}\) of polynomials of degree less than \(n\). In particular
\[
 T_n(b)=T_{n-1}(b_1,\ldots,b_{n-1})(t-c)+P_{n-1}b_n,\qquad c=\sigma(a_n).
\]

## Pairwise determinant criterion

Write \(R_c(x)=xc\) and \(L_a(x)=ax\) for real linear endomorphisms of \(A\), and set \(S_{ij}=R_{\sigma(a_j)}-L_{a_i}\) for \(i<j\). With the same basis of \(A\) for each input block and for each output coefficient in descending polynomial order, one has
\[
 \det T_n=\prod_{1\le i<j\le n}\det(S_{ij}).
\]
Thus universal unique lifting for the prescribed ordered primal factors is equivalent to invertibility of every \(S_{ij}\). This yields a test using \(d\)-dimensional operators and applies even if some of the primal factors repeat. In a singular case the compatible right-hand sides have infinitely many lifts, while other right-hand sides have none.

For the proof, right monic division writes any \(H\in A[t]_{<n}\) uniquely as \(H=q(t-c)+r\), with \(q\in A[t]_{<n-1}\), \(r\in A\). The transform \(H\mapsto(q,r)\) has determinant 1. Its inverse is block triangular with identity diagonal in the descending coefficient order. The remainder is right evaluation
\[
 \mathrm{ev}_c(H)=\sum_k H_kc^k.
\]
In particular, \(\mathrm{ev}_c(H(t-c))=0\) and left multiplication by \(t-a\) transforms the evaluation by \(R_c-L_a\). Here right evaluation is used only in these identities, since the coefficients need not commute with \(c\). It follows that
\[
 \mathrm{ev}_c(P_{n-1}b)=(S_{1n}\cdots S_{n-1,n})(b)=D_nb.
\]
In quotient and remainder coordinates the image of \(T_n\) has block matrix
\[
 \begin{pmatrix}T_{n-1} & J_n\\0&D_n\end{pmatrix},
 \qquad J_nb=\operatorname{quo}_c(P_{n-1}b).
\]
The determinant assertion follows by induction. The case \(n=0\) uses the empty product, and \(T_1\) is the identity.

For central dual quaternions, \(R_{a_j}-L_{a_i}\) is singular precisely when \(a_i\) and \(a_j\) are quaternionically conjugate. Indeed, a nonzero kernel vector \(x\) is invertible and gives \(a_i=x a_j x^{-1}\), and this identity also gives the converse. This recovers unique lifting for prescribed factors with pairwise distinct conjugacy classes. The formula for the entire Clifford algebra uses the grade twist. For example in \(\operatorname{Cl}(1,0,1)\), with \(e^2=1\) in \(A\), choosing \(a_1=a_2=e\) gives \(S_{12}=-2L_e\) invertible. Choosing \(a_1=e,a_2=-e\) gives \(S_{12}=0\) even though the factors are different. For that latter choice the data \(B=tu+v\) are compatible exactly when \(v=-eu\), and all pairs with \(b_1+b_2=u\) are the lifts.

## Exact compatibility and all lifts

This paragraph gives a smaller final-factor test even when \(D_n\) is singular. Let \(W_{n-1}=A[t]_{<n-1}/\operatorname{im}T_{n-1}\) and let \(\pi\) denote its quotient map. Set
\[
 E_n:A\longrightarrow A\oplus W_{n-1},\qquad
 E_n b=(D_n b,\pi J_n b).
\]
For the quotient and remainder \((q,r)\) of \(B\), there is a lift exactly when
\[
 (r,\pi q)\in \operatorname{im} E_n.
\]
For each solution \(b_n\) to \(E_n b_n=(r,\pi q)\), take all earlier lifts of \(q-J_n b_n\) using the test at \(n-1\). The base case has the unique lift of the zero polynomial. The block form proves this assertion directly. In particular the homogeneous fiber dimension is \(\dim\ker T_{n-1}+\dim\ker E_n\). Indeed, projection of the kernel onto its final coordinate surjects onto \(\ker E_n\), with kernel isomorphic to \(\ker T_{n-1}\). For computation, row representatives of \(\pi\) are any basis of the left nullspace of the preceding image matrix. The final-coordinate test has \(d\) unknowns. The earlier factorization can impose constraints even when the remainder test succeeds. For three zero roots in the central dual quaternions, the target \(B=t\) passes the zero-node remainder test, but every lifted dual part is a multiple of \(t^2\).

For a second explicit singular fixture in the central dual quaternions, take \(a_1=a_2=i\). Given \(B=tu+v\), the equations are \(b_2=u-b_1\) and \(v+iu=ib_1-b_1i\). Thus the latter right-hand side must lie in \(\operatorname{span}_{\mathbb R}(j,k)\). The datum \(B=1\) is incompatible. The datum \(B=2k\) is compatible with \(b_1=j+s+wi,\ b_2=-b_1\) for arbitrary real \(s,w\), and these are all of its lifts.

## Repeated real linear factors in dual quaternions

The previous tests apply to every fixed factorization, including repeated factors. In the usual central dual quaternions, repeated *real linear* factors can also be separated at the level of the given polynomial, independently of the order of the primal factors.

Write the primal part as \(R P_0\), where
\[
 R=\prod_r(t-r)^{m_r},\quad
 S=\prod_r(t-r)^{m_r-1},\quad
 W=R/S=\prod_r(t-r).
\]
The distinct numbers \(r\) are the real roots of the primal polynomial and \(P_0\) has no real linear factor. A necessary condition for \(RP_0+\varepsilon B\) to factor is \(S\mid B\). Every ordered quaternion factorization of the primal part has exactly \(m_r\) factors \(t-r\), by taking the quaternion norm polynomial and counting the zero at \(r\). A term in the dual coefficient then contains at least \(m_r-1\) untouched copies of the central factor \(t-r\). This argument proves the displayed divisibility for every \(r\).

When \(S\mid B\), define \(B_R\in\mathbb H[t]_{<\deg W}\) by real-node interpolation
\[
 B_R(r)=P_0(r)^{-1}(B/S)(r),\qquad
 B_0=(B/S-P_0B_R)/W.
\]
Then \(RP_0+\varepsilon B\) factors if and only if \(P_0+\varepsilon B_0\) factors. To see the split, the expressions give
\[
 (P_0+\varepsilon B_0)(R+\varepsilon S B_R)=RP_0+\varepsilon B .
\]
Every \(R+\varepsilon S B_R\) factors with primal roots \(r\). For each \(r\), prescribe the sum of the \(m_r\) corresponding dual corrections to be \(B_R(r)/\prod_{s\ne r}(r-s)\). Upon expanding, the result follows from interpolation. The choices in a repeated block form the affine family defined by this sum.

For necessity of the residual test it remains to justify rearranging a factorization. Adjacent primal factors \(t-r,t-a\) with \(r\) real and \(a\ne r\) commute and the corresponding two-factor lifting maps in either order are invertible. This follows from the pairwise criterion, since \(a-r\) is an invertible quaternion. Hence the adjacent lifted factors can be replaced by factors with the same product and reversed primal order. Moving all real factors to the right gives some \(B_0',B_R'\) in the displayed split, and evaluation at every \(r\) forces \(B_R'=B_R\) and then \(B_0'=B_0\). The formula also applies when there are no real roots, with \(S=W=1\) and \(B_R=0\).

When \(P_0\) has no nonconstant real polynomial factor of either degree, Siegele, Pfurner and Schröcker's Theorem 3.5 gives the exact residual test by factorization of the dual norm. This covers arbitrary multiplicities of real **linear** factors in the original polynomial with this residual hypothesis. In general the remaining freedom to choose a factorization of \(P_0\) is outside the fixed-factor theorem.

## Prior work and verification

The source already derives the coefficient linear system, observes generic uniqueness and gives singular examples. [Siegele, Pfurner and Schröcker (2021)](https://doi.org/10.1007/s00006-021-01123-w) give a norm-based criterion for dual quaternion polynomials whose primal part is free of real factors. Their §3.3 already treats simple real factors and rules out reduced input with a repeated real linear factor by the same divisibility obstruction. The interpolation above specifies the residual polynomial and repeated-block lifts for general input. The pairwise determinant and exact quotient/remainder compatibility criterion address all graded Clifford signatures in the source, for a prescribed primal factorization. [Shirokov (2021)](https://doi.org/10.1007/s00006-021-01173-0) gives basis-free methods for an individual Clifford Sylvester equation. Here the multiplication of all pairwise operators arises from the derivative of the ordered polynomial product.

The source appears in the catalog under both its preprint title (FORM-21880) and journal title (FORM-21756). The [open FORM-21756 audit in PR #1853](https://github.com/Okidoki9903/unsolved-science/pull/1853) concerns Theorem 3 on linear factorization over an involutive division algebra. The earlier FORM-21756 draft on zero norm concerns Remark 2. The present result addresses §6.5 and its fixed ordered lifting system.

The written proof includes the Clifford coordinate identification, determinant computation, finite-dimensional cokernel and the quaternion interpolation. The Lean supplement checks the actual noncommutative polynomial coefficient recurrence, existence and uniqueness of right division, the ordered Sylvester product for right evaluation, the exact recursive lift test, and the equivalence between universal unique lifting and pairwise Sylvester bijectivity. The exact rational verifier independently multiplies products in basis-blade coordinates, checks the determinant and compares the recursive compatibility test to full-system rank. Its fixtures include repeated quaternion factors and both twisted examples.
