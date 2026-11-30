# Equal length spectra without a common quotient

Lauret and Linowitz, [*The spectral geometry of hyperbolic and spherical manifolds: analogies and open problems*](https://nyjm.albany.edu/j/2024/30-31v.pdf#page=37), §8.4, Question 8.9 (printed p. 718), asks whether spherical space forms with equal length spectra share a common finite-degree quotient manifold. The answer is **no**. The unit-round lens spaces $L(5;1,1)$ and $L(5;1,2)$ have equal length sets but admit no common Riemannian quotient manifold. The source defines the length spectrum as a set, so every closed-geodesic length is included and multiplicities are immaterial.

## The length sets

Write $S^3\subset\mathbb C^2$ for the unit sphere and let $g_s$ act by $(z,w)\mapsto(\zeta z,\zeta^s w)$, where $\zeta=e^{2\pi i/5}$ and $s=1,2$. Every nonidentity power has neither complex weight equal to one. Thus both cyclic actions are free, and their round quotients are the indicated lens spaces.

In either quotient, a closed geodesic of length $\ell>0$ lifts under the Riemannian covering to a unit-speed great circle $c$. Its two lifts $c(t)$ and $c(t+\ell)$ of the same parametrized geodesic differ by one fixed deck transformation. The fifth power of that transformation is the identity, so $5\ell\in2\pi\mathbb Z$. Conversely the first coordinate axis gives a great circle on which $g_s$ acts by the angle $2\pi/5$. Its quotient geodesic has length $2\pi/5$, and all positive integral multiples occur by iteration. Consequently both length sets are $(2\pi/5)\mathbb Z_{>0}$. This lens-space calculation is also a special case of the classical period data in [Cianci, §3, Corollary 10](https://arxiv.org/pdf/1608.02816#page=13), which discusses Sakai's earlier work.

## The obstruction to a common quotient

**Lemma.** For a finite group $D$ acting freely and orthogonally on a real unit sphere, any two order-$p$ subgroups are conjugate in $D$, for every prime $p$.

Every abelian subgroup $A\le D$ consists of commuting orthogonal matrices. After complexification they are commuting unitary matrices and share an eigenline. Their action on this line defines a character $\chi:A\to\mathbb C^\times$. If $a\in\ker\chi$, it fixes a nonzero complex vector. At least one of its real and imaginary parts is a nonzero real fixed vector. Freeness now gives $a=1$. Thus $A$ is isomorphic to a finite subgroup of $\mathbb C^\times$ and is cyclic.

Let $P$ be a Sylow $p$-subgroup of $D$ containing an order-$p$ subgroup. Its nontrivial center contains an element $z$ of order $p$. Any order-$p$ element $x$ of $P$ commutes with $z$, so $\langle x,z\rangle$ is abelian and therefore cyclic. A cyclic group has just one subgroup of order $p$, giving $\langle x\rangle=\langle z\rangle$. This proves uniqueness inside $P$. Sylow containment and conjugacy now give the lemma.

Suppose both lens spaces covered a connected Riemannian manifold $N$ by local isometries of finite degree. Composing with their round sphere covers gives two Riemannian universal coverings of $N$. Identify them by a covering isometry. Then the deck group $D$ of the resulting common universal covering is finite and acts freely and orthogonally on the unit sphere. Both lens deck groups become order-five subgroups of $D$, so by the lemma they are conjugate. Conjugation by an ambient sphere isometry descends to a Riemannian isometry of the lens spaces.

However, an isometry of the two lens spaces would lift to a sphere isometry conjugating their cyclic deck groups. The complex eigenvalues of the **real** orthogonal map $g_1$ are $\zeta,\zeta^{-1}$, each with multiplicity two. For any generator $g_2^k$ of the second group they are $\zeta^k,\zeta^{-k},\zeta^{2k},\zeta^{-2k}$, four distinct numbers for $1\le k\le4$. Orthogonal conjugacy preserves this spectrum. This gives the required contradiction. The same obstruction to a common quotient applies to any nonisometric pair of prime-order spherical space forms of the same dimension and prime order.

## Scope of the quotient

The statement above uses the source's definition by a common finite-degree Riemannian quotient **manifold**. The subsequent finite-index wording needs a freeness condition on the ambient action. In the displayed embeddings the two order-five subgroups lie in the finite diagonal group $C_5\times C_5$, and $g_1^{-1}g_2$ in the group they generate fixes the first coordinate circle. Thus they do share a common orbifold quotient, and this example satisfies the finite-index condition if read without freeness.

## More generally, length sets record element orders

For any finite free orthogonal action on a unit sphere of dimension at least two,
$$
  \mathcal L(S^d/\Gamma)=\bigcup_{g\in\Gamma}
    \frac{2\pi}{\operatorname{ord}(g)}\mathbb Z_{>0}.
$$
For one inclusion, a lift of a closed unit-speed geodesic has its period realized by a deck transformation $g$, and its $\operatorname{ord}(g)$-fold iterate has a period in $2\pi\mathbb Z$. Conversely, if $g$ has order $m>2$, a rotation plane has angle $2\pi a/m$ with $\gcd(a,m)=1$. Indeed all complex eigenvalues have exact order $m$, since any nonidentity power with eigenvalue one would have a real fixed vector. A suitable power rotates that plane by $2\pi/m$, giving a quotient period of that length. The order-one and order-two cases follow from great circles and the antipodal map, respectively. Since the element orders present in a finite group are closed under divisors, the length $2\pi/m$ occurs exactly when $m$ is an element order.


## Verification scope

The Lean file `Orders.lean` proves a common-eigenvector lemma by restricting one commuting operator to an eigenspace of the other, derives equality of the cyclic subgroups for commuting order-$p$ elements in a fixed-point-free representation, and proves the full Sylow conjugacy obstruction for finite-dimensional representations over algebraically closed fields. It also verifies that the two exact lists of fifth-root exponents cannot agree up to permutation for any generator of the second deck group. The written proof uses these facts for the complexification of the sphere action, computes the periods by lifting great circles, and identifies geometric common quotients with free ambient actions.
