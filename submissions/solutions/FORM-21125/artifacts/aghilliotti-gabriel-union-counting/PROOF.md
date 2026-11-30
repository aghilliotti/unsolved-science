# Exact Gabriel union counting with linear storage

Let $S\subset\mathbb R^2$ be a set of $n$ sites. For a query $q$, count the sites $x\in S$ lying strictly inside at least one disk with diameter $qy$ for $y\in S$. This is Shahsavarifar's Gabriel Circle Range Counting question. There is an exact data structure using $O(n)$ space, $O(n\log n)$ expected preprocessing and $O(\sqrt n)$ query time with high probability over preprocessing. A deterministic option takes $O(n\log n)$ preprocessing and $O(\sqrt n\log^{O(1)}n)$ worst-case query time. Both are $o(n^{1/2+\epsilon})$ for every fixed $\epsilon>0$. A logarithmic query bound at the same preprocessing scale would give a near-linear algorithm for offline point–line incidence counting. [O'Rourke, *Open Problems from CCCG 2017*, p. 153](https://cccg.ca/proceedings/2018/proceedings.pdf#page=163)

## Reduce the open-disk predicate to the convex hull

Expanding the radius and the squared distance to the midpoint gives
$$
x\in\operatorname{int}\operatorname{disk}(q,y)
\quad\Longleftrightarrow\quad
(x-q)\cdot(y-x)>0.
$$
Write $H=\operatorname{conv}S$. Since the right side is a strict linear inequality in $y$, every disk misses $x$ exactly when
$$
(x-q)\cdot(z-x)\le0\qquad(z\in H).
$$
An interior site can satisfy this only when $q=x$. A dictionary can count this one possible interior miss. Assume first that $H$ has dimension two.

Index the true vertices $v_i$ cyclically counterclockwise and write $e_i=v_{i+1}-v_i$. At $v_i$, all directions into $H$ lie in the nonnegative span of $e_i$ and $-e_{i-1}$. Testing these two directions is therefore sufficient and necessary. Put
$$
a_i=(q-v_i)\cdot e_i,\qquad b_i=(q-v_{i+1})\cdot e_i=a_i-|e_i|^2.
$$
Then $v_i$ is missed precisely when $a_i\ge0$ and $b_{i-1}\le0$. Writing $[P]$ for the indicator of a condition,
$$
[P\wedge Q]=[P]+[Q]-1+[\neg P\wedge\neg Q].
$$
Sum over the vertices and shift the terms involving $b$. As $b_i<a_i$, at least one of $a_i\ge0$ and $b_i\le0$ holds. Consequently, the number of missed vertices is
$$
\sum_i [\,a_i\ge0,\ b_i\le0\,]
+\sum_i [\,a_i<0,\ b_{i-1}>0\,].
$$
The first sum counts closed strips. Geometrically, a strip contains $q$ if its orthogonal projection onto the edge's supporting line is on the closed edge.

The two strict inequalities in the second sum mean that $q-v_i$ has strictly negative dot product with both directions into $H$. They imply that $v_i$ is the nearest point of $H$ to $q$. Indeed, for any $z\in H$,
$$
|q-z|^2-|q-v_i|^2=|z-v_i|^2-2(q-v_i)\cdot(z-v_i),
$$
which is positive when $z\ne v_i$. There is therefore at most one strict correction. The projection can lie on the boundary of a vertex's outward cone, in which case the correction is zero. Keeping the strict tests handles queries exactly on those cone boundaries.

## Collinear boundary sites and degenerate hulls

A site $x$ in the relative interior of edge $i$ is missed exactly when $q$ lies on the inward perpendicular ray from $x$, including its initial point. The directions into $H$ include both tangential directions and an inward direction. Thus $x-q$ has to be perpendicular to the edge and point outward, with zero allowed.

Count all incidences between $q$ and the perpendicular supporting lines through these sites. An incidence fails the ray test only when $q$ is on the strict outward side of that edge. In that case $x$ is the unique closest point of $H$, by the same squared-distance calculation. Hence at most one counted incidence must be removed. It occurs exactly when $q$ is outside $H$, and its closest point is an edge-interior site of $S$. This site can be identified by exact dictionary lookup after computing the projection onto the edge.

If $H$ is a nontrivial segment with endpoints $v_0,v_1$, use the projection coordinate $t=(v_1-v_0)\cdot q$. The endpoint $v_0$ is missed when $t\ge(v_1-v_0)\cdot v_0$, and $v_1$ is missed when $t\le(v_1-v_0)\cdot v_1$. The internal sites are missed exactly at equality of their projection coordinate with $t$. Thus a sorted array suffices. An empty or singleton site set has answer zero.

## Data structure and complexity

Compute the convex hull and the boundary sites in $O(n\log n)$ time. Make two collections of oriented halfplanes for edge strips, one for $a_i\ge0$ and one for $b_i\le0$. The strip count is the sum of the two query counts minus the number of edges. Store the perpendicular lines for edge-interior sites in a third collection. Get their incidence count by subtracting the strict side count from the weak side count.

Each of these queries is a planar halfplane range sum by the usual line–point duality. For example, a primal line $q_2=m q_1+c$ becomes the dual point $(m,c)$. A prescribed side of the line corresponds to one side of $c=q_2-m q_1$ in the dual plane. Divide primal collections by which side is counted. Vertical lines use a sorted array of intercepts. Coincident dual sites can be collected as integer weights. Use boundary-inclusive halfplane queries for the weak counts and the complement of the opposite weak halfplane for the strict counts. If the implementation uses general-position predicates, an infinitesimal translation of the query boundary toward the excluded side includes all equality cases, while infinitesimally smaller symbolic perturbations of the data leave that convention intact.

Use Chan's planar partition tree for the resulting constant number of weighted range sums. Its $O(n\log n)$ construction and $O(\sqrt n)$ query bound hold with high probability simultaneously for all query ranges, in $O(n)$ space. Chen and Morin state the exact closed-halfplane consequence with expected $O(n\log n)$ preprocessing in their Theorem 1. Adopt their formulation and store the sum of integer weights in each node instead of cardinality. The deterministic alternative uses Matoušek's linear-space partition trees with $O(n\log n)$ preprocessing and $O(\sqrt n\log^{O(1)}n)$ query bound. [Chan, Theorems 3.2 and 5.3](https://tmc.web.engr.illinois.edu/optpt.pdf), [Chen–Morin, Theorem 1](https://2012.cccg.ca/papers/paper6.pdf), [Matoušek, *Efficient partition trees*](https://doi.org/10.1007/BF02293051)

For the two possible corrections, make the subdivision of the exterior of $H$ into the outward normal strips over the interiors of edges and the outward cones over vertices. Add the interior of $H$. This subdivision has linear complexity. Each outward strip is bounded by the edge and rays perpendicular to it at its two endpoints. Each cone is between the two rays beginning at its vertex. Their interiors are disjoint by uniqueness of the projection onto a closed convex polygon, and they cover the exterior by the nearest-point characterization. The planar subdivision admits linear-space point location in $O(\log n)$ query time and preprocessing within the overall $O(n\log n)$ bound. At cell boundaries, any incident candidate closest face gives the same projection. The strict tests then determine the corrections exactly. [Kirkpatrick, *Optimal Search in Planar Subdivisions*](https://doi.org/10.1137/0212002)

The answer is $n$ minus the sum of missed vertices, missed edge-interior sites, and missed interior sites. The projection and dictionary queries are asymptotically below the halfplane query cost.

## Reverse reduction from point–line incidences

Take a finite collection of distinct lines and a finite batch of query points. Group the lines by unoriented normal direction. In each group choose a unit normal $d_i$ to the input lines and a perpendicular unit vector $n_i$. Thus the input lines in the group have the equations $q\cdot d_i=c_{ij}$. Add the four coordinate-axis unit normals to the set of outward normals, merging duplicates. The largest circular gap between consecutive normals is then at most $\pi/2$.

For a radius $T>0$ form the polygon given by $n_i\cdot z\le T$ for every chosen normal. Each edge is tangent to the radius-$T$ disk at $Tn_i$. The endpoints on either side of the tangency point are at distances $T\tan(\theta/2)$, where $\theta$ is the angle gap to the corresponding adjacent normal. This follows by intersecting the two tangent lines. The positive minimum of the finitely many $\tan(\theta/2)$ values is computable by sorting and using $\tan(\theta/2)=|\det(n_i,n_{i+1})|/(1+n_i\cdot n_{i+1})$.

Choose $T$ greater than the norms of all query points and large enough that each tangent edge extends past its tangency point in both directions by more than every $|c_{ij}|$ and every query norm. Use the polygon vertices as sites and, on edge $i$, add the site $Tn_i+c_{ij}d_i$ for each input line of that direction. All added sites are strict edge-interior sites. There are $O(n)$ sites, constructible in $O(n\log n)$ real-arithmetic operations for $n$ points and $n$ lines, allowing square roots for normalization. This works with parallel groups of any size.

For each batch query, $q$ lies strictly inside the polygon. All edge strip tests succeed, all corrections vanish, and no interior sites have been added. The perpendicular line for the site $Tn_i+c_{ij}d_i$ is exactly the input line $q\cdot d_i=c_{ij}$. Thus the answer is the number of input lines minus the number of them passing through $q$. A logarithmic Gabriel query time at the requested space and preprocessing scale would yield $O(n\log n)$ offline incidence counting. This implication supplies a conditional barrier to logarithmic queries. The known $O(n^{4/3})$ incidence counting algorithm is due to Chan and Zheng. [Chan–Zheng, *Hopcroft's Problem, Log-Star Shaving, 2D Fractional Cascading, and Decision Trees*](https://arxiv.org/abs/2111.03744)

## Related work

Shahsavarifar's later thesis uses shared endpoints to count pairs of fixed sites whose disks contain a query point. In the 2017 question the query point is a diameter endpoint, and each covered site contributes one to the output. The convex-hull formula above uses that existential quantifier. [Shahsavarifar, §5 and §8.2](https://arxiv.org/abs/1905.10716)

## Verification

The Lean file verifies the squared-distance disk test, the nearest-point comparison, and the summation identity giving the closed-strip count with strict correction. The integer replay independently compares the reduction to brute-force open-disk membership on all 512 subsets of a $3\times3$ lattice and all 49 query locations in the specified $7\times7$ lattice. Its 25,088 cases include collinear hulls, queries on edge perpendiculars, and queries equal to sites. A rational tangent-polygon fixture verifies the reverse reduction on 50 queries with parallel and oblique input lines. The complexity bounds use the cited data structures and the reduction proved here.
