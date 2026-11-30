# No universal Dedekind-complete Banach lattice superalgebra

Problem 12 in Wickstead’s 2017 list asks whether a Banach lattice algebra can embed in a Dedekind-complete Banach lattice algebra in such a way that every lattice algebra homomorphism into a Dedekind-complete target extends uniquely. The answer is negative for the real Banach lattice algebra of convergent sequences. [Wickstead, Problem 12](https://doi.org/10.1007/s11117-017-0488-7)

Use $c$ for the space of convergent real sequences and $\ell^\infty$ for the bounded real sequences, both with pointwise operations and the supremum norm. They are Banach lattice algebras with the constant sequence $1$ as unit. The space $\ell^\infty$ is Dedekind complete because any nonempty family bounded above in its order has a pointwise supremum. The supremum lies above any one fixed member of the family and below the given upper bound, so it is a bounded sequence. The target $\mathbb R$ is also Dedekind complete.

Write $e_n$ for the sequence with value $1$ at $n$ and $0$ elsewhere. The family $\{e_{2n}:n\in\mathbb N\}$ is bounded above by $1$ and by $1-e_{2k+1}$ for every $k$. A supremum in $c$ would be at least each $e_{2n}$ and at most all these upper bounds. Its even coordinates would all equal $1$, and its odd coordinates would all equal $0$. That sequence does not converge, so $c$ is not Dedekind complete.

Suppose that $i:c\to B$ were an embedding with the requested extension property. Applying existence to the inclusion $j:c\to\ell^\infty$ gives a lattice algebra homomorphism $T:B\to\ell^\infty$ extending it. In $B$, take
$$
 b=\sup_n i(e_{2n}).
$$
This supremum exists because $i(1)$ is an upper bound and $B$ is Dedekind complete. The lattice homomorphism $T$ is monotone. Applying it to the inequalities $i(e_{2n})\le b\le i(1)$ and $b\le i(1-e_{2k+1})$ gives
$$
 e_{2n}\le T(b)\le 1,\qquad T(b)\le 1-e_{2k+1} \quad(n,k\in\mathbb N).
$$
Thus $T(b)$ is exactly the indicator of the even coordinates. Only monotonicity of $T$ was needed in this step.

Choose a free ultrafilter $\mathcal U$ on $\mathbb N$. For $x\in\ell^\infty$ set
$$
 L_0(x)=\lim_{n\to\mathcal U}x_{2n},\qquad L_1(x)=\lim_{n\to\mathcal U}x_{2n+1}.
$$
Each limit exists and is unique because the sequence takes values in a compact real interval. Continuity of addition, multiplication, scalar multiplication, maximum and minimum implies that these operations commute with the ultrafilter limit. Each $L_r$ is therefore a lattice algebra homomorphism, sends $1$ to $1$, and has norm $1$ because $|L_r(x)|\le\|x\|_\infty$. Since a free ultrafilter contains all cofinite sets, both $L_0$ and $L_1$ restrict to the ordinary limit on $c$.

The two maps $L_0\circ T$ and $L_1\circ T$ are extensions from $B$ to $\mathbb R$ of that same limit homomorphism on $c$. They differ at $b$, where their values are $1$ and $0$ respectively. This contradicts uniqueness for the target $\mathbb R$ and rules out every candidate $B$.

Dedekind completion has a different extension property for maps preserving existing suprema. The ordinary limit on $c$ is a lattice algebra homomorphism in the finite-operation sense used in Problem 12. It need not preserve existing infinite suprema: each $e_n$ has limit zero, while the supremum of all $e_n$ in $c$ is $1$. [Avilés and Bilokopytov, *The Dedekind completion of an Archimedean ordered vector space as a reflector*](https://arxiv.org/abs/2604.12675)
