# Real \(\ell_2\) answers Gabriyelyan's Problem 2.10 negatively

The additive topological group of real \(\ell_2\) does not embed in Gabriyelyan's uniform null-sequence torus \(\mathbb T_0^H\). Finite-support rational sequences are countable and dense in this separable Banach space. His published Corollary 1.29 says that every characterizable separable Banach space embeds in this torus. In the sentence immediately after Problem 7.12, he explicitly applies that implication to say that a nonembeddable \(\ell_p\) gives a negative answer to his 2012 Problem 2.10. Thus real \(\ell_2\) is a counterexample. The 2012 publisher full text was inaccessible. The statement-to-source mapping uses the author's 2013 paper. [Corollary 1.29, p. 105](https://www.impan.pl/shop/en/publication/transaction/download/product/88776#page=11) [Problem 7.12, p. 124](https://www.impan.pl/shop/en/publication/transaction/download/product/88776#page=30) [2012 source](https://doi.org/10.1016/j.topol.2011.11.060)

The Lean theorem `BanachTorus.real_l2_not_embeddable` excludes every additive topological embedding from Mathlib's actual real \(\ell_2\) into the sup-metric space \(C_0(\mathbb N,\mathbb R/\mathbb Z)\). The theorem `BanachTorus.real_l2_not_characterizable_of_corollary_1_29` applies the exact \(\ell_2\) specialization of the published implication as a premise. Run the following command from the repository root with pinned Lean and Mathlib.

```sh
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21762/artifacts/aghilliotti-banach-null-sequence-torus/Torus.lean
```

The rest of this manuscript gives the surrounding Banach-space argument. It includes the exact linear-embedding criterion used by the Lean proof and ancillary written characterizability results for closed subspaces of \(c_0\) and other finite \(\ell_p\). The contribution claims the negative answer witnessed by real \(\ell_2\).

## Metrics and lifting

Write \(\mathbb T=\mathbb R/\mathbb Z\), with \(\|[s]\|=\operatorname{dist}(s,\mathbb Z)\). On \(\mathbb T_0^H=c_0(\mathbb T)\) use the uniform distance. This generates the same topology as Gabriyelyan's uniform chordal distance, since \(|e^{2\pi i s}-1|=2\sin(\pi\|[s]\|)\) for \(\|[s]\|\in[0,1/2]\). Gabriyelyan records the quotient identification on printed p. 124, referring to his earlier paper on [groups of quasi-invariance](https://arxiv.org/abs/0812.1671). We use the following precise local lifting property of that quotient. The coordinatewise quotient
\[
q:c_0\longrightarrow c_0(\mathbb T)
\]
is a covering map. Indeed, for any \(0<r<1/4\), every element of the open uniform ball \(B(0,r)\) has a unique lift in the real ball \(B(0,r)\), by taking its principal representatives. These representatives tend to zero and their uniform distances agree with the torus distances, since the difference of any two has absolute value less than \(2r<1/2\). Translates by finite-support integer sequences give disjoint sheets and exhaust the preimage of this ball. The map is surjective by choosing principal representatives in \([-1/2,1/2]\) for all coordinates.

Suppose \(f:E\to c_0(\mathbb T)\) is a group homomorphism which is a homeomorphism onto its image. The contraction \((t,x)\mapsto tx\) shows \(E\) is simply connected, and balls are path connected. Thus \(f\) has a continuous lift \(F:E\to c_0\) with \(F(0)=0\). The difference \(F(x+y)-F(x)-F(y)\) is a continuous map from connected \(E^2\) into the discrete kernel of \(q\). It vanishes at \((0,0)\), so it vanishes everywhere. Continuity makes the additive lift real linear. Injectivity follows from that of \(f=qF\), and \(F^{-1}\) on its image is continuous because it is the restriction of \(f^{-1}\circ q\). The range is closed by completeness and the bounded inverse estimate for its norm.

## The dyadic embedding

For \(x\in c_0\) put
\[
\Theta(x)_{n,k}=[2^{-k}x_n],\qquad n,k\ge0.
\]
Choose any bijection \(\mathbb N\cong\mathbb N^2\) to index these coordinates. There are finitely many pairs above any positive distance from zero: only finitely many \(n\) have \(|x_n|\) above that distance, and for each of those only finitely many \(k\) do so after scaling. Hence \(\Theta(x)\) is a null sequence.

For a real number \(s\), if \(|s|\le1/4\), its zeroth coordinate has norm \(|s|\). Otherwise take the least \(k\) such that \(2^{-k}|s|\le1/2\). If \(k=0\) this absolute value exceeds \(1/4\), and if \(k>0\) its predecessor exceeded \(1/2\), so it again exceeds \(1/4\). In both cases the circle norm equals the absolute value. This proves
\[
\min(\|x\|_\infty,1/4)\le\|\Theta(x)\|_\infty\le\|x\|_\infty.
\]
The additive map \(\Theta\) is thus a homeomorphic group embedding, whose restriction to any closed subspace of \(c_0\) gives the converse.

If \(Y\) is an infinite-dimensional closed subspace of \(c_0\), the usual gliding-hump argument gives a closed copy of \(c_0\) in \(Y\). For completeness, choose unit \(y_j\in Y\) with first \(N_{j-1}\) coordinates zero, since those coordinate constraints have finite codimension. Choose \(N_j>N_{j-1}\) so the tail has norm less than \(2^{-j-2}\), with \(j\ge1\). The truncations to disjoint intervals \((N_{j-1},N_j]\) have norm exactly 1. For finitely supported scalars \(a_j\), the norm of their linear combination of truncations is \(\sup_j |a_j|\). The difference from \(\sum_j a_jy_j\) has norm less than \((1/4)\sup_j |a_j|\). Completion gives the required closed copy. A closed subspace of \(\ell_p\) for \(1<p<\infty\) is reflexive, while \(c_0\) is not. A closed subspace of \(\ell_1\) has the Schur property, while the standard unit vectors in \(c_0\) converge weakly to zero with norm 1. This excludes every finite \(p\).

## Characterizing a closed linear subspace

Let \(Y\subseteq c_0\) be closed and real linear. Put \(K=\overline{\Theta(Y)}\) with closure in the product of circles, making it a compact metrizable Abelian group. Each coordinate projection is a continuous character on \(K\). Every point \(z\in K\) obeys \(z_{n,k}=2z_{n,k+1}\) because this relation holds on \(\Theta(Y)\).

First suppose \(z\in K\) passes the sequence of all coordinate projections, with limit zero. For a fixed \(n\), choose a tail on which the principal representatives \(r_k\) of \(z_{n,k}\) satisfy \(|r_k|<1/4\). Then \(r_k-2r_{k+1}\) is an integer of absolute value less than \(3/4\), so it vanishes. Hence \(z_{n,k}=[2^{-k}x_n]\) for every \(k\), by taking the stable value \(x_n=2^k r_k\) on that tail and using the dyadic relation back to \(k=0\). The scalar detection bound just proved shows \(x_n\to0\): otherwise infinitely many different \(n\) provide coordinates with a common strictly positive lower bound. Thus \(z=\Theta(x)\) for a unique \(x\in c_0\).

Let \((\psi_j)_{j\ge1}\) be a countable norm-dense sequence in the real annihilator \(Y^\perp\subseteq \ell_1=c_0^*\). For each \(m\), and each pair \(1\le j\le m\), \(0\le l\le m\), choose a finite-support dyadic linear form \(d_{j,l,m}\) with \(\ell_1\) error less than \(2^{-m}\) from \(2^{-l}\psi_j\). Its coefficients are integer multiples of inverse powers of 2, so a finite integer combination of coordinate characters on \(K\) agrees with \([d_{j,l,m}(x)]\) at any \(z=\Theta(x)\) in \(K\). Concatenate the finite blocks for increasing \(m\), and interleave with the sequence of coordinate projections. Every \(\Theta(x)\) for \(x\in Y\) passes all the tests, since in block \(m\) the distances from zero are at most \(2^{-m}\|x\|_\infty\). Conversely, if \(z\) passes, the coordinate tests yield \(z=\Theta(x)\), and each fixed pair \((j,l)\) yields \([2^{-l}\psi_j(x)]=0\). The only real number all of whose dyadic scalings are integers is zero. By density, every member of \(Y^\perp\) vanishes at \(x\), so \(x\in Y\) by Hahn–Banach. The sequence characterizes precisely \(\Theta(Y)\) in \(K\). The group \(Y\) is Polish, and its continuous monomorphism to \(K\) has dense image, as required.


## Related work and verification

Negro established strong characterizability for Polish locally compact Abelian groups, resolving the separate Problem 2.13. The infinite-dimensional Banach spaces considered here are not locally compact. Gabriyelyan and Morris's 2019 existence theorem for product-torus quotients of infinite-dimensional Fréchet spaces uses a different target topology and a surjective homomorphism. Gabriyelyan's 2024 normed-group representation theorem uses the supremum torus of all bounded sequences or products of reflexive groups. The vanishing-coordinate restriction in the present classification makes a difference. [Negro](https://doi.org/10.1016/j.topol.2013.11.010) [Gabriyelyan–Morris](https://doi.org/10.1016/j.topol.2019.03.009) [Gabriyelyan (2024)](https://doi.org/10.1016/j.jpaa.2023.107557)

The Lean file proves the equivalence for the actual uniform spaces of null real and circle sequences, including the closed-range conclusion for Banach spaces. In addition, it gives an independent Hilbert-space obstruction by constructing, for any proposed continuous linear embedding, vectors with arbitrarily large norm whose images have uniformly bounded norm. At each step one chooses a unit vector orthogonal to the previous sum and in the kernels of finitely many leading output coordinates. The previous sum is small on the remaining coordinates, so the new image stays bounded while the squared Hilbert norm increases by one. In particular Lean proves that the real sequence space \(\ell_2\) admits no additive topological embedding into the uniform null-sequence torus. The characterizing sequence of dual constraints, the author's Corollary 1.29, and the other finite \(p\) cases are handled in the written proof.
