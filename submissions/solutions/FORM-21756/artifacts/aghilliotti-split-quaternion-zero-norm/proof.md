# Complete factorization test for zero-norm split-quaternion polynomials

Li, Scharler and Schröcker set polynomials \(\nu(C)=0\) aside in Remark 2 (manuscript p. 5), adding “Their factorizability requires a separate investigation.” Split quaternions are one of the three principal examples in that paper. The theorem below settles the zero-norm case for split quaternions in every degree, using precisely the authors' Definition 2 of factorization with the original leading coefficient outside the product. [Primary paper, Definition 2 and Remark 2](https://arxiv.org/pdf/1803.06194v6#page=5)

## Theorem

Identify the split quaternions with \(M_2(\mathbb R)\), with characteristic conjugation \(A^*=\operatorname{adj}(A)\). Under this identification, the norm of a polynomial matrix \(C(t)\) is \(\det C(t)\) times the identity. One explicit basis identification sends \(1\) to \(I\) and sends \(\mathbf i,\mathbf j,\mathbf k=\mathbf i\mathbf j\) to
\[
 \begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
 \begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
 \begin{pmatrix}-1&0\\0&1\end{pmatrix}.
\]
These satisfy the split-quaternion relations and form a real basis of \(M_2(\mathbb R)\) together with \(I\). The adjugate fixes \(I\) and negates each of the other basis elements.

Let \(C(t)=C_nt^n+\cdots+C_0\) have \(n\ge1\), \(C_n\ne0\), and \(\det C(t)=0\) as a real polynomial. Then the following are equivalent.

1. There are \(H_1,\ldots,H_n\in M_2(\mathbb R)\) with
   \[
     C(t)=C_n(tI-H_1)\cdots(tI-H_n).
   \]
2. \(\operatorname{im} C_j\subseteq\operatorname{im} C_n\) for every \(0\le j<n\).

In particular, the finite test checks whether the columns of all coefficients lie in the one-dimensional image of the leading coefficient.

## Proof

The coefficient of \(t^{2n}\) in \(\det C(t)\) is \(\det C_n\). Hence \(C_n\) is a nonzero matrix of rank one. If the indicated product exists, expansion shows each coefficient is a right multiple of \(C_n\). This implies the image inclusions.

Conversely, choose a fixed nonzero column \(u\) spanning \(\operatorname{im} C_n\). The image inclusions give \(C_j=u r_j\) for uniquely determined real rows \(r_j\). Write \(r(t)=\sum_{j=0}^n r_j t^j\), with nonzero leading row \(r_n\). We show that every nonconstant real polynomial row of width two has a right factor \(tI-H\) with \(H\) real.

If two evaluated rows \(r(\lambda),r(\mu)\) at real points are linearly independent, their one-dimensional kernels are distinct. Choose nonzero vectors \(v_\lambda,v_\mu\) in those kernels. They form a basis, so define \(H\) by \(Hv_\lambda=\lambda v_\lambda\) and \(Hv_\mu=\mu v_\mu\). The right evaluation \(r[H]=\sum_j r_jH^j\) annihilates both basis vectors because \(r(\lambda)v_\lambda=r(\mu)v_\mu=0\). Thus \(r[H]=0\). This is the two-dimensional diagonalizable right-solvent construction, familiar from the latent-vector criterion for matrix polynomials. [Dennis–Traub–Weber, Theorem 4.1](https://iiif.library.cmu.edu/file/Traub_box00027_fld00072_bdl0001_doc0001/Traub_box00027_fld00072_bdl0001_doc0001.pdf#page=17)

Otherwise, all evaluated rows lie in the span of one nonzero row \(w\). A nonzero evaluated row exists because at least one scalar coordinate polynomial is nonzero. The scalar coordinate identities from this span condition hold at every real \(t\), so they are polynomial identities. Therefore \(r(t)=p(t)w\) for a real nonconstant polynomial \(p\). Choose a real matrix \(H\) with \(p(H)=0\). A real root \(a\) gives \(H=aI\). If there is no real root, take a real \(2\)-by-\(2\) companion matrix of a real irreducible quadratic factor of \(p\). Equivalently, for any complex root \(z\) of \(p\) use the matrix of multiplication by \(z\) on the real vector space \(\mathbb C\), which works in both cases. Now \(r[H]=w p(H)=0\).

Right synthetic division of \(r\) by \(tI-H\) gives a row quotient of degree one less with the same leading row \(r_n\), and constant remainder \(r[H]\). Applying the argument to successive quotients gives \(r=r_n(tI-H_1)\cdots(tI-H_n)\). Left multiplication by \(u\) finishes the proof.

For example, \(\begin{pmatrix}t^2+1&t\\0&0\end{pmatrix}\) factors with \(C_n=\operatorname{diag}(1,0)\), \(H_1=\begin{pmatrix}-1&-1\\0&0\end{pmatrix}\) and \(H_2=\begin{pmatrix}1&0\\-2&0\end{pmatrix}\). The zero-norm polynomial \(\begin{pmatrix}t&0\\1&0\end{pmatrix}\) fails the image test at its constant coefficient.

## Formal verification and prior scope

The Lean theorem `SplitFactorization.zero_norm_factorization_iff` proves both directions for arbitrary coefficient lists with nonzero leading matrix and zero determinant polynomial. It uses equality in \(M_2(\mathbb R[t])\), the original leading coefficient and exactly one linear factor per degree. Its proof includes the leading determinant identity, the column-space equivalence, and the polynomial row factorization. The constant-direction branch uses conjugate complex roots and eigenvectors of the real multiplication matrix, with the two roots allowed to coincide when the chosen root is real. The theorem `quadratic_obstruction` also checks the explicit quadratic below.

From the repository root, run `python tools/lean_check.py --require-compile submissions/solutions/FORM-21756/artifacts/aghilliotti-split-quaternion-zero-norm/SplitFactorization.lean` with the pinned Lean and Mathlib.


Scharler, Siegele and Schröcker explicitly give the same fixed-leading-coefficient
convention at the start of §3 of their later paper on quadratics. Their
Theorem 3.16 obtains one monic right factor, leaving a linear factor
whose constant coefficient is unrestricted. Corollary 3.18 asserts
factorizability for all zero-norm quadratics. The following example
satisfies their zero-norm and linear-independence assumptions and
shows the distinction between that assertion and the broader product
of two linear polynomials that the proof obtains:
\[
\begin{pmatrix}t^2&t\\t&1\end{pmatrix}
=
\begin{pmatrix}t&0\\1&0\end{pmatrix}
\begin{pmatrix}t&1\\0&t\end{pmatrix}.
\]
Its leading coefficient has image spanned by \((1,0)^\top\) and its
linear coefficient has full image. In particular, it refutes the
statement of Theorem 3.16 and Corollary 3.18 under the fixed-leading
convention printed at the start of §3. Similarly, the zero-norm
quadratic \(\left(\begin{smallmatrix}t^2&0\\t&0\end{smallmatrix}\right)\)
has dependent coefficients and fails the same criterion, so Theorem
3.14 under that convention also needs a restriction. That proof uses
conjugation to exchange the rulings, which moves the leading factor
from left to right. The common-image direction of its right-ruling
argument is consistent with the criterion above. [Scharler–Siegele–Schröcker, §3 and §3.4](https://doi.org/10.1007/s00006-019-1037-1)

Scharler and Schröcker's 2021 factorization algorithm works with
monic polynomials and starts from a nonzero norm polynomial; see
§3, Algorithm 2 and Theorem 3.11. The present theorem covers all
positive degrees in the split-quaternion zero-norm case of Remark 2.
The preprint-title catalog alias FORM-21880 concerns a separate
result about ordered lifting in §6.5. Upstream PR #1853 concerns
Theorem 3 of the source on a real-norm division algebra.
[Scharler–Schröcker, §3](https://doi.org/10.1007/s00006-021-01133-8)
[PR #1853](https://github.com/Okidoki9903/unsolved-science/pull/1853)
