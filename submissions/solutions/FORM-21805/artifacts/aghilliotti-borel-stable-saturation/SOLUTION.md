# A Borel classification on the structural-stability saturation

[Foreman's Question 1.5](https://escholarship.org/uc/item/7tr3d4rg) asks whether topological conjugacy on the collection of diffeomorphisms of a fixed compact manifold that are topologically conjugate to a structurally stable diffeomorphism admits a Borel reduction to equality. It does. The domain is Borel, and equality on the natural numbers suffices.

## Proof

Fix the compact smooth manifold $M$. Write $X=\operatorname{Diff}^{\infty}(M)$ with its usual topology and $G=\operatorname{Homeo}(M)$ with its compact-open topology. The same argument holds in class $C^r$ for each fixed $r\ge1$.

The space $X$ is second countable, and the inclusion $\iota:X\to G$ is continuous. For second countability in the smooth case, realize the usual topology by the maps $f\mapsto j^k f$ into the compact-open spaces of maps from $M$ to the corresponding finite-dimensional jet bundles. Each compact-open space is second countable for compact metrizable source and second-countable metrizable target, and there are only countably many jet orders.

The group $G$ is Polish. One model is the closed subspace of $C(M,M)\times C(M,M)$ of pairs $(h,u)$ with $h\circ u=u\circ h=\mathrm{id}_M$. The map spaces have the uniform topology and are Polish because $M$ is compact metrizable. Composition is jointly continuous for the uniform topology on this compact space. The pair topology agrees with uniform convergence of the homeomorphism alone: if $h_j\to h$ uniformly then
$$
 \sup_y d(h(h_j^{-1}(y)),y)\le \sup_x d(h(x),h_j(x))\longrightarrow0,
$$
and uniform continuity of $h^{-1}$ gives $h_j^{-1}\to h^{-1}$ uniformly. This also verifies continuity of inversion and of the indicated inclusion from $X$.

Let $S\subseteq X$ be the structurally stable locus. Every $s\in S$ has an open neighborhood contained in its topological conjugacy class, by structural stability and continuity from the smooth topology to the $C^1$ topology. A countable dense subset of $X$ therefore meets each such class in such a neighborhood. This gives countably many classes meeting $S$, as already shown by Foreman and Gorodetski. Choose representatives $s_i$ for the distinct classes, indexed by a subset $I$ of the natural numbers.

For any $s\in G$, form the centralizer
$$
 H_s=\{h\in G:hsh^{-1}=s\}.
$$
It is closed by continuity of the group operations. The quotient space $G/H_s$ of left cosets $hH_s$ is Polish by the standard closed-subgroup quotient theorem. The map
$$
 G/H_s\longrightarrow G,\qquad hH_s\longmapsto hsh^{-1}
$$
is continuous by the quotient topology and injective by the definition of $H_s$. Hence its range, the topological conjugacy orbit $\mathcal O_s$ in $G$, is Borel by Lusin–Souslin. Taking this orbit in $G$ permits arbitrary topological conjugators, including those that fail to preserve the smooth subspace as a whole. Its intersection with $X$ is the Borel preimage $\iota^{-1}(\mathcal O_s)$.

The domain in Question 1.5 is exactly
$$
 C=\bigcup_{i\in I}\iota^{-1}(\mathcal O_{s_i}).
$$
This union is countable and the sets are disjoint. Assign value $i+1$ to the members of its $i$th set and value zero to the complement of $C$ in $X$. Every fiber is Borel, so this is a Borel map $X\to\mathbb N$. Restricted to $C$, two values agree exactly when the two inputs are topologically conjugate. Equivalently, sending each $f\in C$ to $s_i$ gives a Borel map to a stable representative of its class. If the term structurally stable is allowed to refer to a $C^1$ representative, that representative's stability neighborhood contains a smooth diffeomorphism by smooth approximation in the $C^1$ topology, so the conclusion is the same.

## Sources and verification scope

Foreman and Gorodetski prove countability and classify the stable locus itself in [their 2022 report, p. 8](https://arxiv.org/pdf/2206.09322v1). They separately ask whether its smooth conjugacy saturation is Borel in §4(3). The same saturation is the domain of the classification question in the [2023 workshop report, Question 1.5](https://escholarship.org/uc/item/7tr3d4rg). Its Borel classification here applies the classical orbit argument in the larger homeomorphism group and then takes the smooth preimage.

The closed-subgroup quotient and Lusin–Souslin theorems are standard, as in Theorem 12.17 and Corollary 15.2 of Kechris's *Classical Descriptive Set Theory*. Fixed-orbit Borelness also follows from [Miller's theorem on Borel actions](https://www.mit.edu/~demiller/1977_Miller_PAMS.pdf). These classical facts supply the individual orbit result, while the earlier countability result gives the countable family. Our application identifies the Borel domain and gives its full invariant by taking the ambient orbits and pulling them back.

The Lean supplement uses actual continuous group actions, quotient stabilizers, Borel sigma algebras and a second-countable finer domain. It proves the orbit’s Borelness from Polishness of its quotient by Lusin–Souslin. The theorem `ambient_classification_of_subset` takes a specified set of witnesses, all with a relatively open class neighborhood, and proves that its saturation is Borel and has a Borel natural-valued complete invariant. The specified witness set in the application is the structurally stable locus. The proof restricts the classifier on all open-class witnesses using the set of codes attained by the specified witnesses. The standard closed-subgroup quotient theorem and the topology of the diffeomorphism and homeomorphism spaces enter through the written application.
