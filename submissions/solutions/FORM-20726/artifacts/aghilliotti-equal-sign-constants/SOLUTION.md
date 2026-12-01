# A split unconditional basis with equal sign constants

The answer to Popov's Problem 7 is affirmative for every \(1<p<\infty\), \(p\ne2\), and negative for \(p=1\). The construction shows more: for \(2<p<\infty\), the common unconditional constant can be made arbitrarily large and is attained on a two-dimensional space of \(x\)-dependent functions. [Popov, *On two long standing open problems on \(L_p\)-spaces*, Carpathian Mathematical Publications 12 (2020), §3.5, Problem 7, printed p. 237](https://journals.pnu.edu.ua/index.php/cmp/article/download/3907/4480/8172#page=9).

Write \(E_p=L^p([0,1]^2)\) and \(F_p=\{f(x,y)=f(x)\}\). The unconditional constant here is the supremum of the operator norms of the independent sign changes in the basis, as defined on printed p. 234 of the same paper. The basis will also split the kernel of the norm-one conditional expectation \(P:E_p\to F_p\), \(Pf(x)=\int_0^1 f(x,y)\,dy\). Jensen’s inequality gives \(\|Pf\|_p\le\|f\|_p\), and \(P\) is the identity on \(F_p\).

## Bases on two disjoint pieces

First fix \(p>2\). Cut the square into its two \(x\)-halves and rescale each half to have probability measure. Up to the common factor \(2^{-1/p}\), the resulting norm is the \(\ell_p\) sum of the two cell norms. On each cell start with tensor products of the real \(L^2\)-normalized Haar functions in \(x\) and \(y\), including the constant functions. The tensor Haar basis is unconditional in \(L^p\), with some uniform sign bound \(K_p\). It is orthonormal in \(L^2\). Popov describes the one-dimensional Haar bound in §3.2. [Popov, printed p. 235](https://journals.pnu.edu.ua/index.php/cmp/article/download/3907/4480/8172#page=7).

For completeness, unconditionality of the tensor basis here follows from one-parameter Haar unconditionality and the scalar Khintchine inequality. If \(v=\sum_{ij}a_{ij}h_i(x)h_j(y)\) is a finite sum, independently randomizing each row and each column changes its \(L^p\) norm by factors bounded above and below by constants depending only on \(p\). This follows by applying a one-parameter Haar sign transform in one coordinate with the other fixed, then reversing the two involutions for the lower bound. For fixed \(x,y\), the \(L^p\) probability norm of \(\sum_{ij}\varepsilon_i\delta_j a_{ij}h_i(x)h_j(y)\) is comparable to \((\sum_{ij}|a_{ij}h_i(x)h_j(y)|^2)^{1/2}\). The lower bound is its exact \(L^2\) probability norm. The upper bound follows by applying Khintchine in \(\varepsilon\), Minkowski in \(L^{p/2}\), and Khintchine in \(\delta\). Consequently the \(L^p\) norm of \(v\) is comparable to its square-function norm, which is unchanged by arbitrary signs on the pairs \((i,j)\). The uniform bounds on sign changes yield uniform bounds on finite coordinate projections by averaging with the identity. Density of products of dyadic simple functions then gives an unconditional Schauder basis.

Keep all basis functions except the two cell constants, one from each half. Every kept function lies in \(F_p\) if its \(y\) factor is constant, and lies in \(\ker P\) otherwise. Their restrictions to each half have mean zero. Any signs on the kept functions therefore give a sign operator \(S_i\) on the mean-zero functions of half \(i\). It satisfies
\[
 \|S_i u\|_p\le K_p\|u\|_p,\qquad
 \|S_i u\|_2=\|u\|_2.
\]
These conclusions extend from finite sums since \(p>2\) and each half has probability measure.

## An involution on the cell means

Write \(a=(a_1,a_2)\) for the two cell means. For \(\lambda>1\), let \(T_\lambda\) act on \(a\) by sending the sum-and-difference coordinates \((a_1+a_2,a_1-a_2)\) to
\[
 \bigl(\lambda(a_1-a_2),\lambda^{-1}(a_1+a_2)\bigr).
\]
It has eigenvalues \(1\) and \(-1\). Replace the two omitted constant functions by nonzero eigenvectors in the plane of cell constants. With the other basis vectors unchanged this is an unconditional Schauder basis, since it is an invertible change on a two-dimensional basis subspace. The possible signs on the new plane act as \(A\in\{I,-I,T_\lambda,-T_\lambda\}\).

The exact mean-plane norm is \(L_\lambda=\lambda\). Indeed, if \(a=(u+v,u-v)\) and \(t=\lambda^{-2}\), then \(T_\lambda a/\lambda=(v+tu,v-tu)\). The function \(t\mapsto |v+tu|^p+|v-tu|^p\) is convex and even. Its value for \(0\le t\le1\) is at most its value at \(t=1\), which is \(\|a\|_p^p\). Equality holds when \(u=0\). In operator norm,
\[
  \lambda^{-1}T_\lambda\ \longrightarrow\
  M,\qquad M(a)=\tfrac12(a_1-a_2)(1,1).
\]
Hölder gives \(\|M\|=1\), with equality on the unit sphere only at the two real vectors with \(a_1=-a_2\) and \(|a_1|=|a_2|=2^{-1/p}\). Fix \(0<\delta<2^{-1/p}\). By compactness of the part of the unit sphere where \(\min_i |a_i|\le\delta\), there is an \(\eta>0\) such that for all sufficiently large \(\lambda\),
\[
 \left\|A a/L_\lambda\right\|_{\ell_p^2}^{p}
     \le 1-\eta\quad
 \text{if }\|a\|_{\ell_p^2}=1\text{ and }\min_i |a_i|\le\delta,
 \qquad A\in\{I,-I,T_\lambda,-T_\lambda\}.
\]
For \(A=\pm I\) this uses \(L_\lambda\to\infty\).

## The exact norm of the full sign operator

For real scalars \(a,u\) and \(p>2\), there are positive constants \(c_p,C_p\) such that
\[
\begin{split}
 c_p\bigl(|a|^{p-2}|u|^2+|u|^p\bigr)
  &\le |a+u|^p-|a|^p-p|a|^{p-2}a u\\
  &\le C_p\bigl(|a|^{p-2}|u|^2+|u|^p\bigr).
\end{split}
\]
Indeed the middle expression is \(p(p-1)u^2\int_0^1(1-t)|a+tu|^{p-2}\,dt\). By homogeneity the integral divided by \(|a|^{p-2}+|u|^{p-2}\) is a positive continuous function on the compact set where that sum is one. The inequality also holds at \(a=u=0\). Integrating against the probability measure on a cell eliminates the linear term whenever the fluctuation \(u\) has mean zero.

Set \(L=L_\lambda\), increasing \(\lambda\) as needed. Consider any signs on the full basis and any pair of cell functions \(a_i+u_i\), where \(u_i\) has mean zero. If \(a=0\), then their sign transform has norm at most \(K_p\) times their norm. Suppose \(a\ne0\) and, by homogeneity, \(\|a\|_{\ell_p^2}=1\). Set \(b=Aa/L\) and \(t_i=\|u_i\|_p\). Put \(U=\sum_i t_i^p\). The input norm to the \(p\)-th power, omitting the common measure factor, is bounded below by
\[
  1+c_p\left(\sum_i |a_i|^{p-2}\|u_i\|_2^2+U\right).
\]
The norm of the sign-transformed vector divided by \(L\), to the same power, is bounded above by
\[
  \|b\|_{\ell_p^2}^p
      +C_p L^{-2}\sum_i |b_i|^{p-2}\|u_i\|_2^2
      +C_p K_p^p L^{-p} U .
\]
Here each \(|b_i|\le1\).

If every \(|a_i|>\delta\), take \(C_p L^{-2}\le c_p\delta^{p-2}\) and \(C_pK_p^p L^{-p}\le c_p\). These inequalities make the upper bound at most the lower bound. If some \(|a_i|\le\delta\), use the gap \(\|b\|_{\ell_p^2}^p\le1-\eta\). The estimates \(\|u_i\|_2^2\le t_i^2\le 1+t_i^p\) give the upper bound
\[
  1-\eta+2C_pL^{-2}
       +\bigl(C_pL^{-2}+C_pK_p^p L^{-p}\bigr)U.
\]
This is at most \(1+c_p U\) once \(2C_pL^{-2}\le\eta\) and \(C_pL^{-2}+C_pK_p^p L^{-p}\le c_p\). All thresholds hold for large enough \(\lambda\). Taking also \(L\ge K_p\), this proves that every sign transform on the entire basis has norm at most \(L\).

The cell-constant plane lies in \(F_p\). The sign choice \(T_\lambda\) on this plane has norm exactly \(L\). Therefore the unconditional constant of the full basis and of its \(F_p\) subbasis are both exactly \(L\). The \(F_p\) subbasis spans \(F_p\), since it contains the two cell constants in its span and all other \(x\)-only Haar functions. The remaining vectors span \(\ker P\).

## Duality and the endpoint

For \(1<p<2\), let \(q=p/(p-1)>2\). Apply the construction in \(E_q\) and take the biorthogonal dual basis. An unconditional Schauder basis of a reflexive Banach space is shrinking, so this is an unconditional Schauder basis of \(E_q^*=E_p\). The dual vectors of the \(F_q\) subbasis annihilate \(\ker P\), hence belong to \(F_p\). Every \(F_p\) functional also annihilates the complement basis and therefore expands only along those dual vectors. Under the integral pairing, \(F_q^*\) identifies isometrically with \(F_p\) because each is a copy of the corresponding one-variable Lebesgue space. The coefficient signs of the first-coordinate dual vectors are thus exactly the adjoints of the restricted signs on \(F_q\). Adjoint norms equal primal norms, on both the entire space and the first-coordinate subspace. The two constants in \(E_p\) and \(F_p\) are thus equal.

For \(p=1\) the requested basis cannot exist because the nonatomic \(L^1([0,1]^2)\), isometric to \(L^1[0,1]\), has no unconditional Schauder basis by the classical theorem of Pełczyński. [Kadets–Kalton–Werner, *Unconditionally convergent series of operators and narrow operators on \(L_1\)*, p. 265](https://kaltonmemorial.missouri.edu/assets/docs/blms2005.pdf#page=1).

The argument answers the exact separable question of Problem 7. Popov's Theorem 8 establishes the implication from the nonseparable Problem 6 to Problem 7. The proof here uses independent changes of basis on a fixed pair of cells and makes no inference about the reverse implication.

## Exact transfer to complex scalars

The same real-valued Haar vectors also give the affirmative complex case by an exact averaging argument. For each complex number z, the average of |Re(exp(iθ)z)|ᵖ over θ in [0, 2π] equals cₚ|z|ᵖ, where cₚ is the strictly positive average of |cos θ|ᵖ. Apply the checked real finite sign inequality at every θ to the real part of a rotated complex expansion. Real parts commute with the coefficient signs because both the Haar vectors and signs are real. Integrating cancels cₚ and transfers the same bound to complex expansions. The density and projection averaging arguments extend to complex scalars by taking real and imaginary parts. The real unit witness still attains the bound in the first-coordinate subspace. At p = 1, a complex unconditional basis (uₙ) would give a real unconditional basis consisting of uₙ and iuₙ on the same realified space. Indeed, a finite real coordinate selection replaces each complex coefficient zₙ by one of 0, zₙ, Re zₙ, and i Im zₙ. Each replacement equals λₙzₙ for some |λₙ| ≤ 1. The uniform bound for real signs extends to real multipliers in [−1, 1] by taking convex combinations of signs, and splitting λₙ into real and imaginary parts gives a bound of twice the sign constant. The resulting finite real projections converge by density. Taking real and imaginary parts gives a real isomorphism with the ℓ¹ sum of two real square L¹ spaces, which is isometric to one real square L¹ space by splitting the square into halves. This contradicts the real endpoint. These complex transfers are written arguments. [Kadets–Kalton–Werner, p. 265](https://kaltonmemorial.missouri.edu/assets/docs/blms2005.pdf#page=1)

## Checked statement

`HaarProblem7Real.lean` proves the real answer in `PopovDyadic.popov_problem7_real_full`. It uses Mathlib’s unconditional Schauder basis structure in the Lebesgue Lᵖ space, and proves equality of the exact sign constants by constructing a norm-one vector in the first-coordinate subspace at which an allowed sign transform attains the common bound.

- `squareVolume_eq_restrict` identifies the product of the restricted interval Lebesgue measures with ambient Lebesgue measure restricted to the closed square.
- `firstCoordinate` is the closed range of the isometric pullback by the first projection. The two index families are both countably infinite by `popov_index_enumerations`.
- `signTransform_hasSum` gives the actual signed coefficient expansion. `signNormValues_sup_eq` gives equality of the two suprema. These are the ±1 sign constants defined in the source. [Popov, §3.1, printed p. 234](https://journals.pnu.edu.ua/index.php/cmp/article/download/3907/4480/8172#page=6)
- At p = 1, `PopovEndpoint.no_unconditional_basis_L1_square` proves the stronger assertion that no real unconditional Schauder basis exists. Its signed Radon–Nikodym coefficients and Rademacher square function yield an integrable reproducing kernel. The kernel would reproduce every vertical dyadic strip, contradicting absolute continuity on shrinking strips.

The current catalog checker compiled the standalone file using Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Independent inert-export kernel replay and the out-of-band audit passed on 735 declarations, with only `propext`, `Classical.choice`, and `Quot.sound`. This verification covers the real case. [Catalog checker](https://github.com/Okidoki9903/unsolved-science/blob/764b93894ddee0864c34d8bf8478444dfd93f70f/tools/lean_check.py)
