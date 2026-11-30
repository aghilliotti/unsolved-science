# Necessary conditions for defective chromatic sequences are insufficient

This answers Question 1 in §5 of A. P. Burger, P. J. P. Grobler, I. Nieuwoudt and J. H. van Vuuren, *On an Open Problem in Defective Graph Colourings*, Utilitas Mathematica **76** (2008), 65–77. For every integer $r \ge 64$, the paper's $(4,r)$-basic sequence satisfies both of the necessary conditions in Theorem 1 and cannot be realized by a finite simple graph. The distinct Question 2 asks about $r=4$ and remains outside this result.

Sources [publisher's volume](https://combinatorialpress.com/um/vol76/), [authors' full text](https://www.researchgate.net/publication/260050183_On_an_Open_Problem_in_Defective_Graph_Colourings), [Frick–Henning 1994](https://doi.org/10.1016/0012-365X(94)90260-7).

## A recoloring bound

Write $\chi_d(G)$ for the minimum number of colors in a vertex coloring of a finite simple graph $G$ in which each vertex has at most $d$ neighbors of its color. We prove the following implication for every integer $r \ge 64$:

$$\Delta(G) \le 3r\quad\text{and}\quad \chi_r(G) \le 2\quad\Longrightarrow\quad \chi_{r-1}(G) \le 3.$$

Fix a coloring with at most two colors and defect at most $r$. Independently for each vertex, move it to a new third color with probability $1/6$. For each vertex $v$, let $E_v$ be the event that it has at least $r$ neighbors in its final color. There are two disjoint ways this can happen.

1. If $v$ keeps its original color, it must originally have had exactly $r$ neighbors with that color, and none of these neighbors can have moved. The probability of this case is at most $(5/6)^{r+1}$.
2. If $v$ moves, at least $r$ of its neighbors must move. The number $X_v$ of moving neighbors is independent of the decision at $v$. By Markov's inequality applied to $(5/2)^{X_v}$, independence of the neighbor decisions, and $\deg(v)\le 3r$,

   $$\Pr(X_v\ge r)\le (5/2)^{-r}\,\mathbf{E}[(5/2)^{X_v}] = (5/2)^{-r}(5/4)^{\deg(v)} \le (25/32)^r.$$

   The probability of the second case is at most $(1/6)(25/32)^r$.

Set $p_r=(5/6)^{r+1}+(1/6)(25/32)^r$. The variable support of $E_v$ is contained in the closed neighborhood of $v$. Therefore $E_v$ is jointly independent of all events whose indexing vertices are at distance greater than two from $v$. For every vertex, there are at most $3r$ others at distance one and at most $3r(3r-1)$ at distance two. Thus the event dependency graph has maximum degree at most $D_r=9r^2$.

The following inequalities establish the Lovász local lemma condition. The first is a fixed integer comparison after clearing the denominators of $3(D_{64}+1)p_{64}$:

```text
3 * 36865 * (5^65 * 32^64 + 25^64 * 6^64) < 6^65 * 32^64.
```

For $r\ge64$, $(r+1)/r\le 65/64$, so

$$D_{r+1}+1\le (65/64)^2(D_r+1),\qquad p_{r+1}\le (5/6)p_r,$$

where the second inequality uses $25/32\le 5/6$. Since $(65/64)^2(5/6)=21125/24576<1$, we get $3(D_r+1)p_r<1$ for all $r\ge64$. The [symmetric Lovász local lemma](https://doi.org/10.1365/s13291-022-00247-7) now applies because $e<3$ and hence $e(D_r+1)p_r<1$. Some outcome avoids every $E_v$, giving the required three-coloring.

## Counterexamples to sufficiency

For integer $r\ge64$, take the sequence

```text
x_d = 4   for 0 ≤ d < r,
x_d = 2   for r ≤ d < 3r,
x_d = 1   for 3r ≤ d.
```

This is the $(4,r)$-basic sequence in Definition 1. For completeness, verify Theorem 1 directly. The terms are positive, weakly decreasing and eventually 1. For $0\le i<j$ in the same block, the upper inequality holds since $\lceil(j+1)/(i+1)\rceil\ge1$. If the value drops by a factor of two, then $j+1>i+1$, so the ceiling is at least two. If the value drops from four to one, $j+1\ge3r+1$ and $i+1\le r$, so the ceiling is at least four. These are all cases of $x_i\le x_j\lceil(j+1)/(i+1)\rceil$.

If a graph realized the sequence, then $\chi_r(G)=2$, and the first index $d$ with $\chi_d(G)=1$ would give $\Delta(G)=3r$. The recoloring bound would give $\chi_{r-1}(G)\le3$, contrary to $x_{r-1}=4$. In particular, the instance $r=64$ has 64 initial fours, then 128 twos, then ones forever.

## Reproduction

Run `python3 verify.py` to check the exact endpoint probability bound and the rational inequalities establishing the uniform induction. It also checks Theorem 1 directly on the explicit length-193 prefix of the $r=64$ counterexample. A first-one prefix suffices because the sequence's later terms are 1 and the right side of the inequality is nondecreasing in the later index after the first one. The supplementary `ObstructionArithmetic.lean` checks the source admissibility inequalities for all indices and all $r$, the transfer from the recoloring implication to sequence obstruction, and the local-lemma numerical criterion for all $r\ge64$. The written probability argument establishes the recoloring implication for arbitrary finite graphs.
