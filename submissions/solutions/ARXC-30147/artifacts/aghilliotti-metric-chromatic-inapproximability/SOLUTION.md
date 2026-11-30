# Approximation hardness for the half-chromatic number

Grigoriev and Faulkner ask in §3.3 (“Approximability and bounds”) whether the $n^{1-\varepsilon}$ approximation hardness of ordinary chromatic number also holds for the half-chromatic number of continuous graphs. They also ask for upper and lower bounds in terms of the ordinary chromatic number and $n$. Both questions have an affirmative answer. For every finite simple graph $G$ with unit-length edges,

$$
\left\lceil\frac{\chi(G)}3\right\rceil
\le \chi_{1/2}(\Gamma(G)) \le \chi(G).
$$

Consequently, for every fixed $0<\varepsilon<1$, approximating $\chi_{1/2}(\Gamma(G))$ within $n^{1-\varepsilon}$ is NP-hard, where $n$ counts the vertices of $G$. The lower bound applies to covers with arbitrary real center positions.

## The comparison

Write $k=\chi_{1/2}(\Gamma(G))$ and fix a cover by closed balls of radius $1/2$, colored with $k$ colors so that distinct balls of the same color are disjoint. In a unit-edge realization, vertices are understood as points and isolated vertices, if retained, form singleton components. The hardness proof uses graphs with no isolated vertices and so also applies under the edge-point convention of Definition 3.

Let $S$ be the vertices that are centers of some ball and put $T=V(G)\setminus S$. Adjacent vertices in $S$ have balls meeting at the midpoint of their common edge. The colors of the vertex-centered balls therefore properly color $G[S]$ with at most $k$ colors.

Consider any edge $uv$ with no center in its open interior. A path from a center elsewhere to an interior point of $uv$ enters through one endpoint. If a ball covers a point of $uv$ strictly on the $u$-side of its midpoint, that path must enter through $u$, because entering through $v$ already takes more than $1/2$. If $u$ is not a center, the positive minimum distance from $u$ to centers in its component makes points arbitrarily close to the midpoint on that side impossible to cover. The same applies to $v$. The minimum exists because no two same-color centers can lie on one unit edge, and there are only finitely many vertices, edges and colors. Thus an edge without an interior center has both ends in $S$.

For each color $i$, let $F_i$ be the spanning graph of edges with an interior center of color $i$. Each $F_i$ is a forest. In a hypothetical cycle of length $\ell$, choose one such center per edge. At every cycle vertex, the two consecutive centers have total distance to that vertex strictly greater than $1$. A sum at most $1$ would put the midpoint of the route through the common vertex within $1/2$ of both centers, contradicting disjointness of their closed balls. Summed over the $\ell$ cycle vertices, these totals equal $\ell$, because each center contributes its two distances along its own unit edge. This is a contradiction.

In particular, every edge of $G[T]$ belongs to at least one of the $k$ forests. For each nonempty $W\subseteq T$, its induced subgraph has at most $k(|W|-1)$ edges. The average degree is strictly below $2k$, so every nonempty induced subgraph has a vertex of degree at most $2k-1$. Remove these vertices successively and color in reverse order. This gives a $2k$-coloring of $G[T]$, which together with a disjoint $k$-color palette on $S$ yields $\chi(G)\le3k$.

For the other inequality, place one ball at each original vertex and use any proper coloring of $G$ on these balls. Their unions cover each edge's two closed halves, and vertex centers of the same color have distance at least $2$ or are in different components. Thus $k\le\chi(G)$.

## Approximation hardness

Zuckerman's [Theorem 1.2](https://theoryofcomputing.org/articles/v003a006/v003a006.pdf) gives NP-hardness of $n^{1-\varepsilon/2}$ approximation for ordinary chromatic number. Suppose a polynomial-time algorithm returns an upper estimate $A$ for the continuous optimum with $A\le n^{1-\varepsilon}\chi_{1/2}$. Remove any isolated vertices of the ordinary input, taking care of edgeless inputs directly, and use the same vertex and edge data as a unit-edge continuous graph. The continuous vertex count is at most the ordinary vertex count $n$ and the deleted vertices do not affect $\chi(G)$ on a graph with an edge. The comparison gives

$$
\chi(G)\le 3 A
\le 3 n^{1-\varepsilon}\chi(G)
\le n^{1-\varepsilon/2}\chi(G)
$$

whenever $n\ge 3^{2/\varepsilon}$. For the finitely bounded sizes below the threshold one computes ordinary chromatic number exactly. This would approximate the value of ordinary chromatic number at Zuckerman's forbidden factor. Equivalently, the same transformation sends a gap $\chi(G)\le a$ versus $\chi(G)>3n^{1-\varepsilon}a$ to $\chi_{1/2}(\Gamma(G))\le a$ versus $\chi_{1/2}(\Gamma(G))>n^{1-\varepsilon}a$. The argument also covers an approximation algorithm that returns a feasible continuous cover, by taking $A$ to be its color count.

## Polynomial-size rational certificates

The finite input is the ordinary adjacency data of $G$ and, for the decision version, a color count $k$. The NP-hardness reduction already applies to approximating the optimum value, so it does not depend on an encoding of a ball center. The decision problem also admits polynomial-size rational certificates, as follows.

Given a real cover, each color uses at most one center on each open edge. The center data therefore consist of at most $k(|V|+|E|)$ supports and colors, with a variable $t$ for each open-edge coordinate. We may take $k\le n$, since $n$ colors always suffice. Require $0<t<1$ for open-edge centers, keeping vertex centers fixed. For two centers, the distance is the minimum of the direct route on a common edge, when applicable, and routes via the endpoints of their supports. The latter have lengths equal to endpoint offsets plus a precomputable integer graph distance. For a same-color pair, each finite route length must exceed $1$. A same-color pair cannot share an open edge, so vertex pairs and distinct edge supports give affine constraints. Disconnected pairs need no separation constraint.

For each edge, the parts reached by a ball through each endpoint and directly on its own edge are intervals, expressed by route-specific affine endpoints. For example, if a route to $u$ has length $d$, it supplies $[0,1/2-d]$ measured from $u$ whenever $d\le1/2$. A ball centered at coordinate $t$ on that edge supplies $[t-1/2,t+1/2]$ intersected with the edge. The finite union of these elementary intersections covers the edge. Choose from the real witness a chain of intervals whose first contains $0$, whose last contains $1$, and whose consecutive intervals overlap. Record each chosen source-endpoint route separately and retain its affine constraint d≤1/2. Write the interval overlaps as affine inequalities. The direct intervals can be kept unclipped in these inequalities. The union of the chain then contains $[0,1]$, and intersecting with $[0,1]$ preserves this coverage. Isolated vertices, when included, need only their recorded vertex centers.

The resulting system has polynomially many rational affine constraints and is feasible over the reals. Introduce one common slack $\delta$ for all strict inequalities and restrict $0\le\delta\le1$. The real witness gives some $\delta>0$. Maximizing $\delta$ over the resulting bounded polytope yields an optimal rational vertex with $\delta>0$ and polynomial bit length, by the standard determinant bound for a rational linear system. Its coordinates give a cover with rational centers using at most $k$ colors. A verifier uses integer graph distances, exact center separations and interval union on each edge. Thus the decision problem is in NP, and the hardness also applies to the usual finite-witness formulation.

## Verification and related work

Run `python3 verify.py` for exact rational checks of the geometric decomposition and its discrete coloring procedure. The script verifies the source paper's six-center two-color cover of $\Gamma(K_4)$, a cover with both vertex and interior centers, and ordinary-vertex covers of all labeled simple graphs on one through five vertices. Lean checks the edge endpoint inequalities, the cycle contradiction and the degree-count bound for arbitrary orders. These checks supplement the general graph and complexity arguments.

The source paper gives the vertex-center upper bound in §3.3 and poses the inapproximability and comparison questions in the paragraph “Approximability and bounds” on printed page 10. [Grigoriev and Faulkner, arXiv:2501.14554v2](https://arxiv.org/pdf/2501.14554v2).

The author of unsolved-science PR #1451 proves the same forest and edge-cover structural facts for arbitrary unit-edge graphs in Lemma 1 and applies them to complete-graph asymptotics and a planar lower bound. The contribution here is the general comparison with $\chi(G)$, the hardness consequence and the rational certificate argument. [PR #1451](https://github.com/Okidoki9903/unsolved-science/pull/1451).

PR #949 addresses packing, covering and brambles in other sections. [PR #949](https://github.com/Okidoki9903/unsolved-science/pull/949).
