# Finite-rank self-commutators and the minimum Blaschke–Potapov degree

**Theorem.** Let \(\Phi\in L^\infty(\mathbb T,M_n)\). If \(T_\Phi\) is hyponormal and the rank of its self-commutator is \(r<\infty\), there exists a finite Blaschke–Potapov product \(K\) such that
\[
 \Phi-K\Phi^*\in H^\infty(\mathbb T,M_n),
 \qquad
 \deg(\det K)=r.
\]
Every finite Blaschke–Potapov product in the Cowen set of the same symbol has degree at least \(r\).

This answers Lee's Problem 4 in the affirmative and proves Curto–Hwang–Lee's Conjecture 6.1. Abhinand, Curto and Prasad restated the same conjecture in 2026. The result includes singular positive parts and symbols of unbounded type. [Lee, *Subnormal Toeplitz operators*, printed p. 36, Problem 4](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1935-05.pdf#page=6) [Curto–Hwang–Lee, *Hyponormality and Subnormality of Block Toeplitz Operators*, §6](https://arxiv.org/pdf/1201.5976v2#page=46) [Abhinand–Curto–Prasad, *Hyponormal block Toeplitz operators with finite rank self-commutators*, Conjecture 3.1](https://arxiv.org/pdf/2605.02214v2#page=7).

## The two shifted Hankel operators

On \(H=H^2(\mathbb T,\mathbb C^n)\) let \(S\) be multiplication by \(z\), \(P\) the projection of \(L^2\) onto \(H\), and \(J\) the linear map sending the negative Fourier coefficient at index \(-k-1\) to the coefficient at index \(k\). Set
\[
 T_\Xi=P M_\Xi|_H,\qquad H_\Xi=J(I-P) M_\Xi|_H,
 \qquad X=H_{\Phi^*},\quad Y=H_\Phi.
\]
Multiplication by \(z\) gives \(H_\Xi S=S^*H_\Xi\), so \(X S=S^*X\) and \(Y S=S^*Y\). The Toeplitz product formula follows by inserting \(P+(I-P)=I\) in the product of multiplication operators. It gives
\[
 D:=[T_\Phi^*,T_\Phi]
    =T_{\Phi^*\Phi-\Phi\Phi^*}+X^*X-Y^*Y .
\]
For a Toeplitz operator \(T_\Xi\), \(S^{*m}T_\Xi S^m=T_\Xi\). On the other hand \(H_\Xi S^m=S^{*m}H_\Xi\to0\) strongly because \(S^{*m}\to0\) strongly. Also \(S^m h\to0\) weakly for each \(h\), and finite rank of \(D\) gives \(D S^m h\to0\) in norm. Taking the weak operator limit of the displayed identity sandwiched with \(S^{*m},S^m\) therefore gives \(T_{\Phi^*\Phi-\Phi\Phi^*}=0\). All Fourier coefficients of the symbol of a zero Toeplitz operator are zero. Consequently \(\Phi\) is normal a.e., and
\[
 D=X^*X-Y^*Y\ge0.
\]

## The unitary extension

Let \(\mathcal D=\operatorname{ran}D^{1/2}\), of dimension \(r\), and write \(d:H\to\mathcal D\) for \(D^{1/2}\) with this codomain. Write \(f_k\in\mathbb C^n\) for the \(k\)-th Fourier coefficient of \(f\in H\). For each \(h\in H\),
\[
 \|Xh\|^2-\|Yh\|^2=\|dh\|^2,\qquad
 \|S^*Xh\|^2-\|S^*Yh\|^2=\|dSh\|^2.
\]
Subtract and use \(\|f\|^2-\|S^*f\|^2=\|f_0\|^2\) to obtain
\[
 \|dSh\|^2+\|(Xh)_0\|^2=\|dh\|^2+\|(Yh)_0\|^2.
\]
Thus \( (dSh,(Xh)_0)\mapsto(dh,(Yh)_0)\) is a well-defined linear isometry on its domain subspace in \(\mathcal D\oplus\mathbb C^n\). A zero input has zero output, and linearity follows from the two defining linear maps. The space is finite dimensional, so the isometry extends to a unitary \(U\) by matching orthonormal bases of the complementary subspaces. Write
\[
 U=\begin{pmatrix}A&B\\ C&E\end{pmatrix}
 \quad\text{on }\mathcal D\oplus\mathbb C^n .
\]
For fixed \(h\), set \(d_k=dS^k h\), \(x_k=(Xh)_k\), \(y_k=(Yh)_k\). Replacing \(h\) by \(S^kh\) in the isometry gives
\[
 d_k=A d_{k+1}+B x_k,\qquad y_k=C d_{k+1}+E x_k .
\]
Here \(d_k\to0\) in norm since \(d\) is finite rank and \(S^k h\to0\) weakly, and \(\|A\|\le1\). Iterating the first equation in the second therefore proves
\[
 y_k=E x_k+\sum_{j\ge1} CA^{j-1} B x_{k+j}.
\]
Indeed the finite truncation at \(j=m\) has remainder \(CA^m d_{k+1+m}\), whose norm tends to zero.

## The transfer function is inner and has the right degree

For \(|z|<1\) define
\[
 K(z)=E+zC(I-zA)^{-1}B .
\]
The inverse exists by the Neumann series and \(K\) is a rational matrix function. For \(0<|z|<1\) and \(v\in\mathbb C^n\), let \(w=z(I-zA)^{-1}Bv\). The defining identity gives \(U(w,v)=(z^{-1}w,K(z)v)\). Preservation of norm shows
\[
 \|v\|^2-\|K(z)v\|^2=(|z|^{-2}-1)\|w\|^2 .
\]
Thus \(K\) is contractive on the disk, including at zero by continuity. The same identity for \(|z|=1\), away from the finitely many zeros of \(\det(I-zA)\), shows that \(K(z)\) is unitary. Bounded rational functions have only removable singularities on the closed disk when all poles there are excluded in the open disk and unboundedness rules out poles on its boundary. Hence \(K\) is a rational inner function analytic on a neighborhood of the closed disk.

The analytic coefficient at degree \(j\ge1\) is \(K_j=CA^{j-1}B\) and \(K_0=E\). Therefore the recurrence for \(y_k\) states exactly \(H_\Phi=H_{K\Phi^*}\): the coefficient of \(K\Phi^* h\) at index \(-k-1\) is \(\sum_{j\ge0}K_j(\Phi^*h)_{-k-1-j}\). The power series of \(K\) converges uniformly on the circle, which justifies this multiplication in \(L^2\). Applying the Hankel equality to constant vectors shows that \(\Phi-K\Phi^*\) has no negative Fourier coefficients. As this function is bounded, it belongs to \(H^\infty\). This places \(K\) in the source's Cowen set, with the multiplication order exactly \(K\Phi^*\).

The determinant identity
\[
 \det \begin{pmatrix} I-zA & -zB\\ C&E\end{pmatrix}
   = \det(I-zA)\det K(z)
\]
shows that the numerator before cancellation has degree at most \(r\), since only its first \(r\) rows depend on \(z\) and each depends affinely. Since \(\det(I-zA)\) has no zeros in the open disk, \(\det K\) has at most \(r\) zeros there, with multiplicities. The scalar determinant is rational inner, so this is exactly its Blaschke degree.

For clarity, square rational inner \(K\) is a finite Blaschke–Potapov product in the source convention, allowing a constant unitary factor. Given a determinant zero \(a\) in the disk and a unit vector \(v\in\ker K(a)\), let \(P_v\) project onto \(v\) and \(b_a(z)=(z-a)/(1-\bar a z)\). Right division by \(I-P_v+b_aP_v\) cancels one determinant zero. There is no pole at \(a\), since \(K(z)v\) vanishes there. The divided function is again rational inner since each factor is unitary on the circle. Repeat until the determinant has no disk zeros, and is then a unimodular constant. The terminal matrix and its inverse are both contractive by the maximum principle, so the terminal matrix is unitary at every point. An analytic function with unitary values on the disk is constant, for example because the sum of squares of moduli of the entries of each column is constant. Thus the described finite factorization holds.

## The lower bound for every feasible inner product

Let \(W\) be any finite Blaschke–Potapov product satisfying \(\Phi-W\Phi^*\in H^\infty\). Define \(W^\sharp(z)=W(\bar z)^*\), with analytic coefficients \(W_j^*\). This is again inner and has the same determinant degree. The Fourier multiplication formula gives \(Y=M_{W^\sharp}^* X\) on \(H\), where \(M_{W^\sharp}\) is Hardy multiplication by \(W^\sharp\). As this multiplication is an isometry,
\[
 D=X^*(I-M_{W^\sharp}M_{W^\sharp}^*)X .
\]
This is the earlier factorization used by Abhinand et al. in Lemmas 4.1 and 4.3 of their 2025 paper. The middle operator projects onto \(H\ominus W^\sharp H\). This subspace has dimension \(\deg(\det W^\sharp)\). One elementary rank-one Blaschke–Potapov factor has codimension one, the single scalar condition that the \(v\) component vanish at \(a\). These codimensions add under products since \(H\ominus UVH=(H\ominus UH)\oplus U(H\ominus VH)\) for inner matrices \(U,V\). Thus \(\operatorname{rank}D\le\deg(\det W)\). Apply it to the constructed \(K\) and combine with the numerator bound to obtain equality. [Abhinand–Curto–Hwang–Lee–Prasad, *Subnormal block Toeplitz operators*, §4](https://arxiv.org/pdf/2605.02186v2#page=8).

In particular the constructed \(K\) is a constant unitary when \(r=0\). This gives the affirmative answer to Abhinand–Curto–Prasad's Problem 4.1 without a determinant condition, and the theorem gives Problems 4.3–4.4 under both bounded-type regimes. Their Problem 4.2 asks whether the equality holds for a prescribed product. For example \(\Phi(z)=z I_n\) is a pointwise normal symbol, the self-commutator rank is \(n\), and every \(W(z)=z^m I_n\), \(m\ge1\), is feasible with degree \(mn\).

## Relation to earlier results

The scalar statement is the theorem of Nakazi and Takahashi (1993), cited by Curto–Hwang–Lee and Lee. The proof uses the classical unitary-extension and Schur-transfer-function method. Here the state space comes from the finite-rank **difference** of the Hankel Gram operators. Either Hankel operator can have infinite rank. The finite-rank factorization gives a unitary realization whose state space has exactly the dimension needed for the degree upper bound. The rational Leech equation also admits state-space methods, with stable rational analytic data as its hypotheses. Hwang–Kim–Kim's rank formula concerns rational Toeplitz tuples and expresses their rank via inner coprime factors and a residual scalar-operator rank. The 2026 preprint's Theorem 3.6 assumes a condition on each row of the symbol's adjoint and Theorem 3.8 considers an analytic-symbol case. Their journal version explicitly leaves the complete conjecture open in §4. [ter Horst, *Rational matrix solutions to the Leech equation*](https://arxiv.org/abs/1301.5116) [Hwang–Kim–Kim, *A rank formula for the self-commutators of rational Toeplitz tuples*, §2](https://doi.org/10.1186/s13660-016-1125-x) [Abhinand–Curto–Prasad, preprint §3](https://arxiv.org/pdf/2605.02214v2#page=7) [journal §4](https://dergipark.org.tr/en/download/article-file/5391031#page=10).

The August 2026 paper by Abhinand et al. also announces a Nakazi–Takahashi extension. Abhinand's 2025 dissertation identifies a manuscript of that same title and authorship among its three sources. The dissertation's scalar extension in Theorem 2.2.3 assumes a supplied finite Blaschke product and a range condition. Its block result in Theorem 4.3.2 assumes a supplied finite Blaschke–Potapov product and gives a sufficient normality condition, and Theorem 5.3.1 treats subnormality for analytic operator-valued symbols. These are the three directions described in the final Wiley abstract. The dissertation separately lists the full rank–degree conjecture as open on printed p. 78, as does the March 2026 paper. The August paper was available for comparison through its abstract, references and a September paper's citation of its operator-valued hyponormality criterion. Access to its final theorem statements would allow a direct comparison. [Abhinand, 2025 dissertation, Preface, §2.2, §4.3, §5.3 and p. 78](https://scholar.uoc.ac.in/items/9e054c5d-7c14-417f-959e-f46b238929de) [Abhinand et al., 2026 Wiley abstract](https://doi.org/10.1002/mana.70235) [Bala–Pandey, September 2026, pp. 2–3](https://arxiv.org/pdf/2609.30801v1#page=2).

## Verification

`FiniteDefect.lean` verifies the finite-dimensional unitary extension from the two shifted norm identities, the finite truncation and its norm-convergence limit for a contracting state block, the transfer-function norm identity, and the determinant degree bound for a polynomial matrix with \(r\) affine rows and the remaining rows constant. The Hardy-space reduction, transfer function, and Blaschke–Potapov factorization are established in the written proof.
