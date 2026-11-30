# The least universal dimension for analytic 2-isometries of fixed norm

Question 11 of Bermúdez, González and Pelló asks for a bounded $m$-isometry whose invariant restrictions, taken up to unitary equivalence, include every $m$-isometry on a separable Hilbert space. For each prescribed $R>1$, even the analytic 2-isometries of norm exactly $R$ with rank-one defect and one-dimensional wandering space require a host of Hilbert dimension at least $2^{\aleph_0}$. This bound applies to hosts that are $m$-isometries of any finite order. It is attained by a norm-$R$ analytic 2-isometric host for this whole subclass. [Bermúdez–González–Pelló, §5, Question 11](https://matematicas.unex.es/~extracta/Vol-28-2/28B2Berm.pdf)

Write $\Delta_A=A^*A-I$ for the defect of a bounded operator $A$, and say $A$ is analytic when $\bigcap_{n\ge0}A^nK=\{0\}$. All Hilbert spaces below are complex. Our inner product is linear in its first argument. Let $D_k^A(x)$ denote the $k$-th forward difference at zero of $n\mapsto\|A^nx\|^2$. By the binomial formula and polarization of a self-adjoint operator, the source's $m$-isometry identity is equivalent to $D_m^A(x)=0$ for every $x$. Applying this at $A^nx$ and expanding in the basis $\binom{n}{j}$ shows that each squared orbit norm is a polynomial in $n$ of degree at most $m-1$.

## The fixed-norm test family

Let $\sigma=\sqrt{R^2-1}$, let $S$ be the unilateral shift on $\ell^2(\mathbb N)$, and let $e_j$ be its coordinate unit vectors, indexed from zero. For each unimodular $\zeta$ consider the classical Brownian shift on $\ell^2(\mathbb N)\oplus\mathbb C$,
$$
B_\zeta(f,c)=(Sf+\sigma c e_0,\zeta c).
$$
Orthogonality of $Sf$ and $e_0$ gives
$$
\|B_\zeta(f,c)\|^2-\|(f,c)\|^2=\sigma^2|c|^2.
$$
In particular, the exact norm is $R$, attained at $(0,1)$. Polarization gives $\Delta_{B_\zeta}=\sigma^2P_{\mathbb C}$, of rank one. The defect quadratic form is preserved by $B_\zeta$, which proves the 2-isometry identity. The equation $B_\zeta^*(f,c)=0$ is equivalent to $f=f_0e_0$ and $\sigma f_0+\overline\zeta c=0$, so $\ker B_\zeta^*$ is one-dimensional. [Agler–Stankus, Part II, §5](https://doi.org/10.1007/BF01261201)

The iterate formula is
$$
B_\zeta^n(f,c)=\left(S^nf+\sigma c\sum_{j=0}^{n-1}\zeta^{n-1-j}e_j,\zeta^nc\right).
$$
If $(g,d)$ belongs to every range, the first $n$ coordinates of $g$ must satisfy $g_j=\sigma d\,\zeta^{-1-j}$ for $j<n$. Thus the entire sequence has constant modulus $\sigma|d|$. Square summability forces $d=0$ and every $g_j=0$. This proves analyticity. Since the shift is injective and a vector of any nonzero eigenvalue lies in every range, its point spectrum is empty.

## The dimension lower bound

Suppose first that a 2-isometric host $A$ on a Hilbert space $K$ contains $B_\zeta$ as an invariant restriction for each $\zeta$ in a nonempty set $\Lambda$. Thus for each $\zeta$ there is a linear isometry $J_\zeta$ with $A J_\zeta=J_\zeta B_\zeta$. The squared orbit norm of $A$ at any $x$ is
$$
\|A^nx\|^2=\|x\|^2+n\langle\Delta_A x,x\rangle .
$$
Its nonnegativity at all $n$ forces $\Delta_A\ge0$. Set $D=\Delta_A^{1/2}$. The identity $A^*\Delta_A A=\Delta_A$ implies that $Dx\mapsto DAx$ is a well-defined linear isometry on $\operatorname{ran}D$, extending to the closure as an isometry $V$.

Put $v_\zeta=J_\zeta(0,1)$ and $u_\zeta=J_\zeta(e_0,0)$. The defect of a vector $J_\zeta y$ in the host is the defect of $y$ in its own space, since the embedding preserves the norms of $y$ and its image under $B_\zeta$. Thus $Du_\zeta=0$ and $\|Dv_\zeta\|=\sigma>0$. On the other hand $Av_\zeta=\zeta v_\zeta+\sigma u_\zeta$. Applying $D$ shows that $Dv_\zeta$ is an eigenvector of $V$ for $\zeta$. Preservation of inner products gives
$$
\langle Dv_\zeta,Dv_\eta\rangle
=\zeta\overline\eta\langle Dv_\zeta,Dv_\eta\rangle.
$$
Different phases therefore give orthogonal nonzero vectors in $K$. In particular $\dim K\ge|\Lambda|$, and any one test shift also forces $\dim K\ge\aleph_0$.

Now allow $A$ to be an $m$-isometry for any finite $m$. Let $L$ be the closed linear span of the invariant embedded shift spaces. It is invariant under $A$. For $x$ in their algebraic span, write $x=\sum_{j=1}^r x_j$ with each $x_j$ in one of the embedded spaces. Every $\|A^n x_j\|$ is $O(\sqrt{n+1})$, since the test operators are 2-isometries. Hence $\|A^n x\|^2=O(n+1)$ by the triangle inequality. The orbit polynomial of such an $x$ has degree at most one, since a polynomial of greater degree cannot have this growth on the nonnegative integers. Thus $D_2^A(x)=0$ on the algebraic span and, by continuity, on $L$. Applying the 2-isometric lower bound to $A|_L$ proves the claim for any finite order.

## Sharpness

For $\Lambda$ as above, the direct sum $\bigoplus_{\zeta\in\Lambda} B_\zeta$ has norm $R$, is a 2-isometry, and contains each test shift. The intersection of its ranges is zero since every coordinate of a vector in that intersection lies in the intersection for its own summand. The sum has Hilbert dimension $\max(\aleph_0,|\Lambda|)$. Taking all phases yields the continuum lower bound even for inputs of rank-one defect. The same dimension suffices for the whole fixed-norm analytic subclass by taking a direct sum of all its members on a single model for each separable Hilbert dimension. Each operator on such a model is determined by countably many complex matrix entries. Hence there are at most continuum many choices, and their direct sum has norm $R$ and is analytic. The rank-one defect and the dimension-one wandering condition are conditions on the inputs.

## Relationship to earlier results

The unrestricted negative answer to Question 11 for $m\ge2$ follows from a published weighted-shift family. Jabłoński and Stochel give 2-isometric shifts with squared weights $(1+a(n+1))/(1+an)$ for $a\ge0$ and norms $\sqrt{1+a}$. A bounded host bounds all restriction norms. Every 2-isometry is an $m$-isometry for $m\ge2$, so the norms already preclude such a host. For $m=1$, the direct sum of all separable isometries, on fixed coordinate models, gives the upper bound by the same counting argument. Distinct unimodular eigenvalues in an isometric host force orthogonal eigenvectors, so the continuum is necessary and sufficient. [Jabłoński–Stochel, Lemma 6.1 and Proposition 6.2](https://doi.org/10.1017/S001309159900139X)

The individual Brownian shifts, their phase parameter, and their invariant restrictions are established. Das, Das and Sarkar classify equivalence of restrictions of Brownian shifts, and their later vector-valued paper treats the corresponding invariant-subspace description. Here the ambient host is allowed to be any finite-order $m$-isometry. The defect-space isometry detects the phases simultaneously in one host, even though its embedded shifts have empty point spectrum. [Das–Das–Sarkar, Theorem 2.1](https://doi.org/10.1007/s10231-025-01596-7), [vector-valued version](https://arxiv.org/abs/2507.21818)

Agler and Stankus construct a Brownian unitary lift for each individual 2-isometry at prescribed covariance, and Jabłoński, Jung and Stochel study strong limits of Brownian unitaries and closure under sums at fixed covariance. Rydhe, discussing Richter's model for analytic 2-isometries with $\dim\ker T^*=1$, distinguishes a single invariant-restriction host from a family of individual models in the paragraph after Proposition 1.2. The continuum obstruction applies to such a common host at a single covariance. [Agler–Stankus, Theorem 5.80](https://doi.org/10.1007/BF01261201), [Jabłoński–Jung–Stochel, Theorems 1.2–1.5 and Proposition 1.6](https://doi.org/10.1090/proc/17460), [Rydhe, §1 after Proposition 1.2](https://arxiv.org/abs/1803.01133)

## Verification

The pinned Lean file constructs the Brownian shifts on complex $\ell^2$ using coordinate zero for the scalar summand. It verifies the norm, second defect identity, and analyticity, and proves `orthogonal_host_vectors` for any injectively phase-indexed set of such embeddings in a 2-isometric host. It also verifies the consequence of the classical unbounded weighted-shift family. The adjoint defect rank and wandering dimension of the Brownian inputs, the Hilbert dimension bounds, and the reduction of finite-order hosts to 2-isometric hosts are proved above.
