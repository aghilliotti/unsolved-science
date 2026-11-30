# The structural-zero condition for basic moves

Yoshida's Problem 4 asks which patterns of forbidden cells allow the legal \(2\times 2\) moves to connect every two-way table fiber with positive row and column sums. Rapallo and Yoshida also pose this as Problem 1. The answer depends on whether allowed cells have finite upper bounds. With positive finite bounds on all allowed cells and with at least one positive-margin fiber, the exact condition is chordal bipartiteness. With unbounded allowed cells, the theorem below gives an exact finite criterion and a sharp sample-size cutoff. [Yoshida, 2010, Problem 4, pp. 20–21](https://doi.org/10.18409/jas.v1i1.5) · [Rapallo and Yoshida, 2010, Problem 1, p. 804](https://www.ism.ac.jp/editsec/aism/pdf/062_4_0785.pdf#page=20)

Kahle, Rauh and Sullivant gave earlier algebraic criteria for the positive-margins property using binomial primary decompositions, including necessary and sufficient tests that coincide when the decomposition is prime. The results here concern structural-zero patterns in two-way tables. That paper gives a necessary and a sufficient primary-decomposition test that can differ, with an equivalence in the prime case. The direct finite tests below impose no decomposition hypothesis and give a sharp sample-size cutoff in the unbounded setting. [Kahle, Rauh and Sullivant, §2 and Lemma 2.5](https://doi.org/10.1216/JCA-2014-6-2-173)

## Setup and result

Let \(B\) be the bipartite graph with \(I\) row vertices and \(J\) column vertices, with one edge for each allowed cell. A table is a nonnegative integer on each edge. Its margins are the sums at vertices. A basic move adds a unit on two opposite edges of a 4-cycle and subtracts a unit on the other two, provided all entries remain allowed. An isolated vertex prevents any positive-margin tables, so in that case the connectivity assertion is vacuous.

**Bounded criterion.** Suppose every edge \(e\) has a fixed positive finite integer capacity \(U_e\). All positive-margin fibers are connected by basic moves if and only if \(B\) has an isolated vertex or has no induced cycle of length at least six. This equivalence holds for each choice of the capacities.

**Unbounded criterion.** For an induced cycle \(C\) of length \(2k\ge 6\), write \(u_C,v_C\) for its two alternating unit tables. For each inclusion-minimal set \(D\) of allowed edges whose endpoints cover every vertex outside \(C\), write \(\mathbf{1}_D\) for its unit table. All positive-margin fibers are connected by basic moves if and only if the two tables
\[
u_C+\mathbf 1_D,\qquad v_C+\mathbf 1_D
\]
are connected by basic moves for every such \(C,D\).

In particular, a pattern of forbidden cells fails in the unbounded model if and only if some positive-margin fiber of total at most \(I+J-3\) is disconnected. For every \(I,J\ge3\), there is a pattern whose first failing total is exactly \(I+J-3\).

## Cycle moves connect the fibers

Orient the nonzero edges of the difference between two tables \(X,Y\) with equal margins. Direct an edge from its row to its column if the count must decrease and in the opposite direction if it must increase, with multiplicity equal to the unsigned difference. At each vertex the incoming and outgoing multiplicities are equal. If the difference is nonzero, choose a directed simple cycle. Subtract one unit on its row-to-column edges and add one unit on its column-to-row edges. This stays between \(X\) and \(Y\) on each changed coordinate and strictly decreases the sum of absolute differences. Iterating connects the tables by feasible even-cycle moves. This works with or without upper bounds.

A chord of a simple cycle splits it into two shorter even cycles. Each inherits the original signs away from the chord. The two signs at the chord are opposite. In the unbounded model, perform the submove that adds at the chord first. In the bounded model, do this if the chord is below its capacity. If the chord is at capacity, it has a positive count, so perform the submove that subtracts there first. The two submoves use disjoint original edges, and the second restores the chord. Both are feasible. Induction on the cycle length shows that induced-cycle moves connect every fiber. The chord-splitting argument is the standard one behind the quadratic Markov basis for chordal bipartite graphs. Dyer and Müller use the related fixed-degree switching idea for perfect matchings. The bounded proof below allows arbitrary positive integer capacities and all positive margins. [Ohsugi and Hibi, 1999](https://doi.org/10.1006/aama.1998.0615) · [Dyer and Müller, Lemma 2.3](https://doi.org/10.5802/afst.1469)

## Proof of the bounded criterion

If the graph is chordal bipartite, every induced-cycle move is a basic move, so the argument above proves connectivity.

Suppose there are no isolated vertices and \(C\) is induced of length at least six. Construct both tables by using their alternating units on \(C\) (each cycle-edge capacity is at least one) and filling every edge that touches a vertex outside \(C\) to its capacity. They have the same margins, which are positive. At every outside vertex the margin equals the sum of all incident capacities. Every table in this fiber must therefore fill every outside edge to capacity. The remaining margins on \(C\) are one at each vertex. As \(C\) is induced, there are exactly two tables in the fiber. No basic move connects them. This gives the required obstruction for any fixed positive capacities.

## Proof of the unbounded criterion and cutoff

Necessity holds because the two specified tables have equal margins, with positive margins from the cycle units on \(C\) and from \(D\) outside \(C\).

Conversely, consider a feasible induced-cycle step \(X\longleftrightarrow Y\) in a positive-margin fiber. It is basic when the cycle has length four. For a longer cycle, write
\[
X=u_C+P,\qquad Y=v_C+P
\]
after possibly swapping \(u_C\) and \(v_C\), where \(P\) is a nonnegative integer table. Outside \(C\), each positive margin must be supplied by \(P\). Choose an inclusion-minimal subset \(D\) of the support of \(P\) that covers the outside vertices. The condition provides a basic-move path between \(u_C+\mathbf{1}_D\) and \(v_C+\mathbf{1}_D\). Add the fixed nonnegative table \(P-\mathbf{1}_D\) at every step of that path. Nonnegativity and every move are preserved. This yields a basic-move path from \(X\) to \(Y\). Apply this replacement to each induced-cycle step.

Each edge of a minimal cover \(D\) has a private vertex outside \(C\), and different edges have different private vertices. Hence \(|D|\le I+J-2k\). The two reduced witness tables have total at most \(k+|D|\le I+J-k\le I+J-3\).

For sharpness start with a 6-cycle on three rows and three columns. Attach each new row as a leaf at one existing column, and attach each new column as a leaf at one existing row. Every leaf entry is fixed by its margin and consumes at least one unit. Two distinct residual cycle tables with equal margins differ along the full cycle, so they each use at least three residual units. Consequently no positive-margin fiber with total smaller than \(I+J-3\) can fail. At that total assign one unit at every leaf and use the two alternating tables on the 6-cycle. Both are feasible, and the graph contains no 4-cycle.

## Reproduction

Run the bundled Python verifier with --verify. It independently groups all small tables by their margins and tests adjacency by comparing their integer entries. It compares that search with the padded-cycle criterion and the bounded chordal-bipartite criterion for every \(3\times 3\) and \(3\times 4\) pattern. It also tests the forbidden-diagonal \(4\times4\) pattern, where the bounded and unbounded answers differ, and checks sharpness examples with leaves. The bounded census includes an induced six-cycle with an isolated row, and a separate exhaustive test exercises unequal nonunit capacities.

`Padding.lean` formalizes the translation and bounded-padding reduction for finite positive-margin probes, conditional on the full-move reachability furnished by the cycle argument above. The graph-specific cycle decompositions, sharpness construction and bounded criterion are established in the written proof.
