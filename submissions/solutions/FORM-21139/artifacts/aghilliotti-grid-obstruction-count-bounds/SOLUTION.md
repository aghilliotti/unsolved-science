# Bounds for rectangle-free grid obstruction sets

Gasarch asks in §3, item 2 to narrow the gap between the lower bound about 2√c and the upper bound 2c² on the number of minimal grids that admit no rectangle-free c-coloring. For every integer c≥2, every prime power q≤c, and every positive integer D, we prove

    2 floor(c/2) ≤ |OBS_c| ≤ 2(c²−q²) + 2D + 2 floor(c²(c−1)/D).

In particular, the count is Ω(c) and O(c^(61/40)) for all c, with upper bound O(c^(3/2)) when c is a prime power.

In fact, there is a distinct obstruction with each smaller side c+1,…,c+floor(c/2), and each transpose is also an obstruction. This proves a linear lower bound in the number of colors. [Gasarch, *Open Problems About Grid Coloring and The Complexity of Grid Colorings*, §3, item 2](https://doi.org/10.1145/2993749.2993758) · [Author-hosted text](https://www.cs.umd.edu/~gasarch/open/compgrid.pdf)

A rectangle has four cells in two distinct rows and two distinct columns. Let W_r be the largest width of a c-colorable grid with n=c+r rows, for 1≤r≤c. We establish explicit bounds on W_r.

## Column construction

Within a column, a color used s≥1 times accounts for binom(s,2) pairs of rows sharing that color, at least s−1. Across all colors in that column there are at least n−c=r such pairs. A given pair of rows can share a given color in at most one column. There are c binom(n,2) such slots in total. Thus

    W_r ≤ U_r = c binom(c+r,2) / r.

For the lower bound, partition the row pairs into t matchings, each having h=floor(n/2) edges. The round-robin decomposition has t=n−1 when n is even. When n is odd, add one dummy row, use the even decomposition, and remove the dummy edge from each of the n matchings, giving t=n. For the even construction, label one row ∞ and the other n−1 rows by integers modulo n−1. In round k match ∞ to k and match k−i to k+i for i=1,…,h−1. Each row appears once per round. Every finite pair has exactly one midpoint modulo the odd integer n−1, so appears in one round. Thus th=binom(n,2).

Fix one of these matchings and label its h edges by i=0,…,h−1. Make a list of all hc edge-and-color pairs. For each k=0,…,c−1, put the pairs (i, i+k modulo c), in order of increasing i, into the next h positions of the list. Every possible pair appears exactly once. Split the list into consecutive groups of length r, discarding the final short group.

Every full group uses distinct edges and distinct colors. Because r≤h≤c, a group inside a single round has this property. If r=h, group boundaries coincide with round boundaries. If r<h, a group spanning a boundary consists of a suffix from one round and a prefix from the next. Suppose these have lengths a,b with a+b=r. For an edge index i of the suffix and j of the prefix, we have i≥h−a and j≤b−1, so

    2 ≤ h−r+1 ≤ i−j ≤ h−1 < c.

In particular the edges differ and their colors cannot coincide, since coincidence would require i−j to be 1 modulo c. This covers every group.

For each full group make a column by giving its r selected row pairs their indicated, distinct colors. Since the pairs form a matching, this fills 2r rows. The remaining n−2r=c−r rows receive the c−r remaining colors bijectively. The only repeated same-color row pairs in this column are the r specified pairs. None ever recurs in its color across all columns, because each matching edge has been paired with each color at most once, and different matchings have disjoint edge sets. Thus the columns give a rectangle-free grid of width t floor(hc/r), proving

    U_r − t < t floor(hc/r) ≤ W_r ≤ U_r.

## Distinct minimal obstructions

For 2≤r≤floor(c/2), expand the upper bounds to obtain

    U_{r−1} − U_r = (c/2) · [(c²−c)/(r(r−1)) − 1].

If c≥2r, then

    c²−c − 4r(r−1) = (c−2r)(c+2r−1)+2r > 0.

It follows that the difference exceeds 3c/2. The rounding loss t for the construction at r−1 is at most c+r−1<3c/2, so W_{r−1}>U_r≥W_r. At r=1, all widths with c rows are colorable by assigning different colors to the rows.

Therefore the grid on c+r rows and W_r+1 columns is minimally noncolorable for every 1≤r≤floor(c/2). Deleting a column gives a colorable grid by the definition of W_r, and deleting a row gives a colorable grid by the strict inequalities or the c-row construction. Every proper subgrid is contained in one of these two smaller grids. Furthermore c≥2r implies floor(hc/r)≥2h, so W_r≥2th=n(n−1). The transpose has its smaller side in a different coordinate. Neither the original grids nor their transposes repeat, giving the stated bound.

Fenner, Gasarch, Glover and Purewal already give the pair-count upper bound and a matching-based construction that packs color groups in blocks of size r. Their construction reaches width floor(c/r) binom(c+r,2), and their Theorem 4.5 then obtains the square-root lower bound on the obstruction count. Grouping all edge-and-color pairs in each matching above moves the floor to hc/r and bounds the rounding loss by one column per matching. This is what makes a linear number of threshold decreases provable. [Fenner et al., *Rectangle Free Coloring of Grids*, Corollary 2.12 and Theorems 3.6, 4.5](https://arxiv.org/pdf/1005.3750v2)

## Upper bound

If a rectangle-free c-coloring has n rows and m columns, write s_i for the count of color i in a column, allowing s_i=0. The sum of s_i is n, and by Cauchy–Schwarz the sum of their squares is at least n²/c. Hence each column uses at least n(n−c)/(2c) same-color row-pair slots. As before, across all columns each slot is used at most once. Thus for n>c,

    m ≤ c²(n−1)/(n−c) = c² + c²(c−1)/(n−c).

For prime power q, use the affine coloring of Ken Berg and Quimey Vivas over the finite field F_q, as presented by Fenner et al. Index the rows by (a,b) and the columns by (x,y) from F_q², and color entry ((a,b),(x,y)) by ax+b+y. For two distinct rows to have the same color within a column, their difference equation (a−a′)x+(b−b′)=0 must hold. If a=a′, this is impossible because b differs. Otherwise it determines a unique x. Among columns with that x, distinct y give distinct colors. Therefore a pair of distinct rows cannot share a given color in two columns. The q² by q² square and every subgrid of it are c-colorable when q≤c. Berg extends the construction to q² by (q²+q), which Gasarch records in §5. [Fenner et al., Theorems 3.14 and 3.15](https://arxiv.org/pdf/1005.3750v2) · [Gasarch, §5](https://www.cs.umd.edu/~gasarch/open/compgrid.pdf)

The obstruction dimensions are an antichain in the componentwise order. If one coordinate is fixed, there is at most one obstruction with that coordinate in that position. Write the dimensions in increasing order n≤m. We count the sorted obstructions and then allow at most two orientations each. We always have n>c, because otherwise assigning distinct colors to the rows colors the grid. We also have m>q², because both sides at most q² would fit in the affine square.

Fix D≥1 and put A=c²(c−1). There are at most D−1 sorted obstructions with smaller side n<c+D, one for each n in c+1,…,c+D−1. If n≥c+D, deleting a column from the larger side produces a c-colorable n by (m−1) grid. The column bound applied to this grid gives

    q² < m ≤ c² + floor(A/D) + 1.

There is at most one sorted obstruction for each integer m in this interval. Its number of integer values is c²−q²+floor(A/D)+1. Adding the two cases and counting orientations gives 2(c²−q²)+2D+2 floor(A/D), as claimed.

Take D=ceil(c√(c−1)). Then D≤c√(c−1)+1 and A/D≤c√(c−1), so the upper bound is at most 2(c²−q²)+4c√(c−1)+2. At prime-power c, choosing q=c makes the first term zero. For general sufficiently large c, Baker, Harman and Pintz give a prime q in [c−c^(21/40),c]. Then c²−q²=(c−q)(c+q)≤2c^(61/40), and the c^(3/2) term also fits the claimed O(c^(61/40)) bound. [Baker, Harman and Pintz, *The Difference Between Consecutive Primes, II*, introduction](https://doi.org/10.1112/plms/83.3.532)

## Reproduction

Run `python3 verify.py` to construct the grid colorings and check the repeated-row-pair criterion for every column. It also checks the strict threshold arithmetic, affine squares in prime fields, balanced column color counts, and the integer endpoints of the upper bound.

`ThresholdGap.lean` checks the exact cap difference and its strict bound, the separation of matching-edge indices across consecutive rounds, and the algebraic rearrangement of the upper pair-count bound. The arguments above prove the general bounds.
