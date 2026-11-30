# A linear lower bound for rectangle-free grid obstruction sets

Gasarch asks in §3, item 2 to narrow the gap between the lower bound about 2√c and the upper bound 2c² on the number of minimal grids that admit no rectangle-free c-coloring. For every integer c≥2,

    |OBS_c| ≥ 2 floor(c/2) ≥ c−1.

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

Run python3 verify.py to construct the colorings and check the repeated-row-pair criterion for every generated column. Threshold arithmetic is checked independently over a larger range.

ThresholdGap.lean checks the exact cap difference and its strict bound, along with the separation of matching-edge indices in a group that crosses consecutive rounds.
