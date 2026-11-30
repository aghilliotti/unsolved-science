# Convex range closure does not imply convex subrange closure

Sofi's Problem 2.23 asks whether a countably additive nonatomic vector measure with convex range closure must have a convex subrange closure at each fixed mass. The answer is negative even if the range of every restriction has convex norm closure. [Sofi, *Filomat* 26:5 (2012), Problem 2.23](https://doi.org/10.2298/FIL1205037S)

Let $\Omega$ be the disjoint union of two copies of $[0,1)$ with their Borel sets. Write $E_1,E_2\subseteq [0,1)$ for the components of a measurable subset $E\subseteq\Omega$, and use $\lambda$ for Lebesgue measure on $[0,1)$. Enumerate the half-open dyadic intervals in $[0,1)$ as $(I_j)_{j\geq 1}$ with $I_1=[0,1/2)$. For a Borel subset $A$ of $[0,1)$ define its centered moment sequence by
$$
 d(A)_j=2^{-j}\bigl(\lambda(A\cap I_j)-\lambda(A)\lambda(I_j)\bigr).
$$
The target Banach space is $X=\mathbf R\oplus_1\ell^1\oplus_1\ell^1$, and the vector measure is
$$
 \mu(E)=\bigl(\lambda(E_1)+\lambda(E_2),\,d(E_1),\,d(E_2)\bigr).
$$
Each absolute centered moment before weighting is at most $\lambda(A)$, so $\|d(A)\|_1\leq\lambda(A)$ and $\|\mu(E)\|\leq 2(\lambda(E_1)+\lambda(E_2))$. Finite additivity follows coordinatewise. For any countable disjoint union, subtracting the sum for the first finitely many terms leaves the value of the tail union, whose norm tends to zero by the bound. Thus $\mu$ is countably additive. It is nonatomic because each $E$ of positive total scalar mass has a subset of strictly intermediate scalar mass, which is recorded in the first coordinate. Scalar-null sets have zero vector measure.

## Every restriction has convex norm closure

Fix a measurable $Y\subseteq\Omega$, two measurable subsets $P,Q\subseteq Y$, and $t\in[0,1]$. For a positive integer $N$, choose a dyadic grid fine enough that each of $I_1,\ldots,I_N$ is a union of grid cells. In each copy and each grid cell $C$, choose a Borel subset of $Y_i\cap C$ with measure
$$
 t\lambda(P_i\cap C)+(1-t)\lambda(Q_i\cap C).
$$
This lies between zero and $\lambda(Y_i\cap C)$ and is realizable by nonatomicity of the finite scalar restriction. The union of the chosen pieces gives a set $E^{(N)}\subseteq Y$. The total mass and the first $N$ coordinates of each centered block of $\mu(E^{(N)})$ match those of $t\mu(P)+(1-t)\mu(Q)$ exactly. Each remaining coordinate differs by at most $2\cdot 2^{-j}$. The sum over both tails is at most $4\cdot 2^{-N}$. Thus every such line segment is contained in the norm closure of the restricted range. Continuity of convex combinations extends this statement to endpoints in that closure.

## The fixed-mass subrange fails convexity

Put $p=(1,0,0)$. Each of the two full copies of the unit interval has vector measure $p$. These are the only measurable sets of vector measure $p$, up to null sets. Indeed, if $\mu(Y)=p$, the equalities $d(Y_i)=0$ imply that the two finite measures $B\mapsto\lambda(Y_i\cap B)$ and $B\mapsto\lambda(Y_i)\lambda(B)$ agree on every dyadic interval. They agree on all Borel sets by uniqueness on the generating $\pi$-system of dyadic intervals and the empty set. Evaluating at $B=Y_i$ gives $\lambda(Y_i)=\lambda(Y_i)^2$, so each component has scalar mass either zero or one. The first coordinate requires exactly one component to have mass one.

The subrange at $p$ includes the vector measure of the left dyadic half of either full copy. Denote the two resulting values by $v_1,v_2$. Their respective first coordinates within their active centered-moment blocks both equal $\tfrac12(\tfrac12-\tfrac14)=\tfrac18$. Their inactive blocks are zero. The midpoint therefore has first centered coordinate $\tfrac1{16}$ in both blocks.

For any measurable $E\subseteq Y$ with $\mu(Y)=p$, the inactive component of $Y$ is null, and so the corresponding centered block of $\mu(E)$ is zero. The subrange hence lies inside the union of the two closed subspaces in which one centered block is zero. Its norm closure stays in that union. The midpoint of $v_1,v_2$ lies outside the union and in fact has distance at least $\tfrac1{16}$ from it. This disproves convexity of the subrange closure.

The hypothesis here is Sofi's printed requirement of convex closure. The construction also satisfies that requirement on every restriction. The classical finite-dimensional subrange theorem specifically gives convex and compact subranges for atomless measures into finite-dimensional space. [Dai and Feinberg](https://doi.org/10.1090/S0002-9939-2013-11864-2)
