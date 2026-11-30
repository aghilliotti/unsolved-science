# Maximum rectangular-island counts with bounded integer heights

Problem 10.1 of [Eszter K. Horváth's survey](https://doi.org/10.18514/MMN.2013.798) points to the bounded-height rectangular island problem for boards with at least four rows. The antecedent is Section 3 of [Máder and Makay](https://www.teaching.math.rs/vol/tm1413.pdf), which asks for the maximum on an m-by-n board using heights 1 through h. Their last section gives a 4-by-4 example at height 3 that requires a different construction from the simpler boards.

The following finite transfer-matrix formula determines this maximum for every positive m, n, and h. For fixed m and h, its matrix is independent of n. It can be evaluated with a linear scan in n or with logarithmically many max-plus matrix products. Here two cells are neighbors if they touch by a side or a corner, as in the source.

## Reduction to rectangular components

Write H for a board's height assignment. A rectangle R is an island if its minimum height is greater than the height of every outside neighbor. Equivalently it is a whole connected component at the cutoff q equal to its minimum height, where the cutoff retains all cells of height at least q and uses the indicated neighbor relation. A rectangular component at any cutoff is an island, since its outside neighbors have height below the cutoff.

For an arbitrary H, let the family contain all its islands. The full board is an island. Any two islands are either nested or disjoint and nonadjacent. Indeed, connected components of two superlevel sets are disjoint or nested, and in the disjoint case both islands lie in the lower of their two superlevel sets, so an edge between them would attach the higher island to the lower component. If an island properly contains a second island, the inner island has strictly larger minimum height. There is a neighbor of the inner rectangle in the outer rectangle by connectivity of the outer rectangle, and that neighbor has height below the inner minimum.

Organize the islands by inclusion with the full board at depth 1. The strictly increasing minima along any chain imply depth at most h. Give each cell the depth of the deepest member containing it. At level q, the superlevel set of this new assignment is the union of the depth-q rectangles. They are disjoint and nonadjacent, so each is a rectangular component. Each family member appears as a component at its depth, preserving every original island using heights 1 through h. An assignment with maximal count can therefore be sought among assignments whose superlevel components are rectangular at every level.

## Formula

A column profile is an m-tuple u of heights in {1,...,h}. Write R(u) for its set of runs (q,a,b), where [a,b] is a maximal nonempty interval of row positions of height at least q, for some q in {1,...,h}. Let A(u) be those runs in R(u) having a cell of height exactly q. Two profiles u,v are compatible when for each level q, any two runs from the two columns whose row intervals are at distance at most one have identical row intervals. Take u and v from adjacent columns. Their runs touch in the king graph exactly at row distance at most one. If a superlevel component is a rectangle, all its participating runs are identical intervals. Conversely, with compatibility at every boundary, a component can extend only across identical runs, and is a rectangle. This establishes that the compatibility test enforces precisely the required global restriction.

A state is a pair (u,B), with B a subset of R(u). Each run in R(u) names a component open at the current column. Its membership in B means a height-q cell has occurred somewhere along that run's open component. For a transition to profile v, require compatibility and update by
$$
 B'=(B\cap R(v))\cup A(v),\qquad w=|B\setminus R(v)|.
$$
The weight adds the number of flagged components that close on this boundary. Each island is counted once. A component at cutoff q is chosen for counting exactly when its minimum is q. For an island R there is exactly one such cutoff, namely q = min H on R, regardless of the number of cutoffs at which R is a component.

Let T have the transition weight w in the indicated state pair and minus infinity in every other entry. Use max-plus arithmetic, so matrix addition uses maximum and multiplication uses ordinary addition. Set the row vector alpha to 0 at states (u,A(u)) and minus infinity elsewhere. Set the column vector beta at (u,B) equal to |B|. Then the desired maximum is
$$
 I_h(m,n)=\alpha T^{n-1}\beta .
$$
The terminal score closes all remaining components. For each compatible height assignment the state sequence is uniquely determined and its weight equals its number of islands. Conversely, every feasible state sequence represents a compatible height assignment. The reduction proves that this is the optimum over all height assignments. This argument also covers n=1, when T to the power zero is the max-plus identity.

The number of profiles is h^m, with at most h ceil(m/2) runs per profile, so the number of states is at most h^m 2^{h ceil(m/2)}. For fixed m,h the time for a linear pass is O(n) arithmetic operations; matrix powering uses O(log n) matrix products of this fixed size. Swapping the board dimensions allows the smaller dimension as the profile width. The same normalization permits replacing h by min(h,m+n-1), because a proper inclusion of nonempty rectangles strictly increases the sum of their dimensions.

The supplied Python computation uses the linear pass and compares it with direct examination of all height assignments for small boards. It computes I_3(4,4)=9 and I_3(4,5)=11, including the first case highlighted by Máder and Makay.

## Explicit values for four and five rows at height three

For every integer k at least zero and r in {0,1,2,3}, the same transfer system gives
$$
\begin{aligned}
 I_3(4,4+4k+r)&=7k+(9,11,12,15)_r,\\
 I_3(5,4+4k+r)&=9k+(11,14,16,19)_r .
\end{aligned}
$$
The values at n=1,2,3 are (4,5,8) for m=4 and (5,7,10) for m=5.

Let $D_n$ be the vector of exact scores at column $n$, and let $P$ be the operation of making four transitions. Interpret missing coordinates as minus infinity in all inequalities. For $(m,\delta)=(4,7)$ or $(5,9)$, the checker verifies $P D_4\le D_4+\delta$ componentwise. Monotonicity and invariance under adding a scalar give $P^kD_{4+r}\le D_{4+r}+k\delta$. For the lower bound, start from $D_{4+r}$ and delete any state whose score after applying $P$ to the retained vector is less than its retained score plus $\delta$. At termination this produces a vector $L$ with $L\le D_{4+r}$ and $PL\ge L+\delta$. The checker verifies that $L$ has 120 finite entries when m=4 and 380 when m=5 and that closing all components gives the same optimum from $L$ as from $D_{4+r}$. It follows that closing $P^kD_{4+r}$ gives at least that optimum plus $k\delta$, matching the upper bound.
