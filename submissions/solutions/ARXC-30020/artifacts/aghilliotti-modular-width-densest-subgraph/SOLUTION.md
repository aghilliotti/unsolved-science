# Densest k-Subgraph parameterized by modular width

> **Verification status:** Awaiting full problem-specific verification. The full claim has a written proof. The Lean artifact checks selected lemmas, and the Python artifact checks a finite set of examples. Those checks leave the general claim awaiting formal proof or an exact certificate that covers all inputs.

The first question in §7.3 of Ajwani et al., *Open Problems in (Hyper)Graph Decomposition*, asks whether Densest $k$-Subgraph is fixed-parameter tractable when the parameter is modular width. The problem is **W[1]-hard** under fixed-parameter many-one reductions, even on a single bounded-size substitution of threshold graphs. Conversely, it belongs to FPT if FPT = W[1]. Together these statements prove that the requested fixed-parameter algorithm exists exactly if FPT = W[1]. In particular the answer is negative under the usual separation hypothesis.

The input for the decision problem is a finite simple graph $G$, a vertex budget $K$, and an edge threshold $E$. It asks whether a subset of at most $K$ vertices induces at least $E$ edges. When $K\le |V(G)|$, we may require exactly $K$ vertices, because adding vertices cannot decrease the edge count. Optimization and decision are equivalent through threshold queries and binary search. The parameter is the modular width of $G$, as defined in the survey. [Ajwani et al., §7.3, printed p. 25](https://arxiv.org/pdf/2310.11812#page=25).

## 1. Encoding Multicolored Clique by cardinalities

Start with Multicolored Clique on $h\ge2$ nonempty color classes, with distinct vertex IDs from $1$ to $n$. Take $N=n+1$ and $T=2(n+Nn+1)$. Write $X_i$ for a choice with allowed values $2u$ where $u$ is in class $i$, and $Y_j$ for a choice with allowed values $2Nv$ where $v$ is in class $j$.

For each ordered pair $(i,j)$ add a variable $Z_{ij}$. Its allowed values are $T-2u-2Nv$ for permitted pairs $(u,v)$. For $i\ne j$ the permitted pairs are edges between the two classes. For $i=j$ the pairs are precisely $(u,u)$ in that class. All these permitted values are positive even integers. If a variable has no permitted value, the Multicolored Clique instance is negative and we output a fixed negative instance. Otherwise impose the equations

$$X_i+Y_j+Z_{ij}=T \quad (1\le i,j\le h).$$

The map $(u,v)\mapsto u+Nv$ is injective on the IDs in question. The diagonal equations enforce the same ID in the row and column variables of each class. The other equations enforce every corresponding edge. Thus admissible values satisfy the equations exactly when the original graph has a multicolored clique.

For each variable $i$ constructed so far let $U_i$ be the largest permitted value. Add a separate complement variable $\widehat i$ with every integer in $[0,U_i-2]$ available, and impose $y_i+y_{\widehat i}=U_i$. To allow interpolation below, augment the allowed set of each original variable by $0$. Its complement equation excludes choosing $0$, because the complement has capacity $U_i-2$. These equations also give a common total $L=\sum_i U_i$ for all variables together, summing over the original variables $i$ only. Let $\mathcal C$ denote the collection of all triple and complement equations. Write $T_A$ for the target of the equation on its variable set $A\in\mathcal C$.

Each variable pair occurs together in at most one equation. Each original variable occurs in at least two equations, each complement variable in exactly one. All targets are even. Write $\ell_i$ for the number of equations containing a variable, $t_i=\sum_{A\ni i}T_A$, $b_i$ for its capacity, and $P=\sum_i b_i$ for the sum of capacities of all variables. In particular $L\le P$.

## 2. Regular quotient and threshold modules

Form a graph $J_0$ with one vertex per variable, joining the variable pairs that occur together in an equation. Write $D=\Delta(J_0)\le 2h+1$. Embed $J_0$ as an induced subgraph of a $D$-regular graph $J$ as follows. Take $2D+2$ labeled copies of $J_0$. For each original label $i$, let $\delta=D-\deg_{J_0}(i)$. Join its copies cyclically using the differences $\pm1,\ldots,\pm\lfloor\delta/2\rfloor$, adding the antipodal difference $D+1$ if $\delta$ is odd. This adds exactly $\delta$ distinct edges at each copy of $i$. Designate the first copy of $J_0$ as the actual variables, and call the other vertices dummy vertices. Each edge of $J$ outside the designated $J_0$ is incident to at least one dummy. Put $m=|V(J)|$ and use $H=\overline J$ as the quotient graph. It is $(m-1-D)$-regular. For a dummy we set $\ell_i=t_i=b_i=0$.

Choose a single even core size $C$ large enough that

$$C/2 > \frac12 + \max_i t_i + (\max_i\ell_i+2)(P+1).$$

One choice is $C=2[1+\max_i t_i+(\max_i\ell_i+2)(P+1)]$. Every module $M_i$ has a clique of size $C$, called its core. The module for a dummy consists of this core alone. Each other module also has $b_i$ independent leaves whose neighborhoods are nested initial segments of the core. We now choose the segment lengths.

For module $i$ define the quadratic function

$$F_i(y)=\binom{C}{2}+(C/2+t_i)y-\tfrac12(\ell_i-1)y^2.$$

For original variables, interpolate $F_i$ linearly between consecutive allowed values, including $0$, up to $b_i=U_i$. Because these values are even, the interpolant has integer slopes. Because $\ell_i\ge2$, its slopes are nonincreasing, and it equals $F_i$ precisely at the allowed values. At every intermediate integer it is strictly below $F_i$. For complement variables, $F_i$ is linear and we take the whole interval $[0,b_i]$. In both cases, the slopes lie between $0$ and $C$. In fact the largest possible slope is at most $C/2+t_i$, and every slope is at least $C/2+t_i-(\ell_i-1)b_i\ge0$ by our choice of $C$. For each unit interval of the interpolant, assign one leaf whose neighborhood size is that interval's slope. All lengths are integers and the leaves with largest lengths come first.

Let $f_i(x)$ be the maximum number of edges induced by $x$ vertices of $M_i$. For $0\le x\le C$, it is $\binom x2$. For $x=C+y\ge C$, there is an optimum containing the entire core. Replacing a selected leaf by a missing core vertex cannot decrease the edge count, since every remaining neighbor of that leaf lies in the core and is adjacent to the replacement. With the full core present, select the $y$ leaves with largest lengths. Therefore $f_i(C+y)$ is the prescribed interpolant for $0\le y\le b_i$, and is at most $F_i(y)$ with equality exactly at its allowed values. The same assertion on the singleton domain $y=0$ holds for dummies.

These modules are threshold graphs. For example, remove any isolated leaves first. If vertices remain, the first core vertex is then dominating and can be removed, lowering the remaining leaf lengths by one. Iterating gives a construction by adding isolated or dominating vertices, hence a decomposition using only disjoint unions and complete joins. Build $G=H[M_1,\dots,M_m]$ by substituting the modules into $H$. Its modular width is at most $\max(2,m)$.

## 3. A single edge threshold enforces all equations

Set $K=mC+L$. A possible selection of exactly $K$ vertices has module counts $C+y_i$, where some $y_i$ may be negative. Then $\sum_i y_i=L$, and $\sum_{i:y_i>0} y_i\le P$. Put $Z=\sum_{i:y_i<0}|y_i|$ so that $0\le Z\le P$. For its module counts, the largest attainable number of induced edges is

$$\sum_i f_i(C+y_i)+\sum_{ij\in E(H)}(C+y_i)(C+y_j).$$

Define the local slack $\sigma_i=F_i(y_i)-f_i(C+y_i)$. It is nonnegative at every $y_i\ge0$. For $y_i=-z<0$ the clique formula gives

$$\sigma_i=z(C/2-\tfrac12-t_i-\ell_i z/2)>Pz,$$

using $z\le P$ and the choice of $C$. In particular, any negative $y_i$ incurs strictly positive slack.

The quotient is regular, so the terms linear in the $y_i$ from the cross edges sum to $C(m-1-D)L$. Since $H$ is the complement of $J$,

$$\sum_{ij\in E(H)} y_i y_j = \tfrac12(L^2-\sum_i y_i^2)-\sum_{ij\in E(J)}y_i y_j.$$

Write $J^+=E(J)\setminus E(J_0)$ with the designated copy understood. Because each original pair occurs in at most one equation,

$$\sum_{A\in\mathcal C}\left(\sum_{i\in A}y_i\right)^2 = \sum_i \ell_i y_i^2 + 2\sum_{ij\in E(J_0)}y_i y_j.$$

It follows by expanding the squares that the maximum edge count at the selected module counts is exactly

$$E_* - \tfrac12\sum_{A\in\mathcal C}\left(\sum_{i\in A}y_i-T_A\right)^2 - \sum_i \sigma_i - \sum_{ij\in J^+}y_i y_j,$$

where the input threshold is the integer

$$E_* = m\binom{C}{2}+|E(H)|C^2+C(m-1-D)L+\tfrac C2 L+\tfrac12\left(L^2+\sum_{A\in\mathcal C}T_A^2\right).$$

Every dummy has $y_i\le0$. A term $-y_i y_j$ on $J^+$ can be positive only when a negative dummy is adjacent to a positive variable. For each such dummy $i$, the sum of its positive neighbors' values is at most $P$. Consequently the total possible positive contribution from the final sum is at most $PZ$. If $Z>0$, the slack alone is strictly greater than $PZ$, and the edge count is strictly below $E_*$. If $Z=0$, all dummy values are zero. The edge count reaches $E_*$ exactly when all slacks and all squared deviations vanish. This is equivalent to all variable values being permitted and all the equations in $\mathcal C$ being satisfied. Every such count vector is realized by taking a local optimum in each module. This proves equivalence with the original instance.

There are $2(h^2+2h)$ variable vertices, hence $m=(2D+2)2(h^2+2h)=O(h^3)$. Each permitted value, capacity or target is $O(n^2)$, so $P=O(h^2 n^2)$ and $C=O(h^3 n^2)$. The graph has $mC+P$ vertices. Its vertices and edges can therefore be written explicitly within a fixed-parameter time bound in $h$, with polynomial exponent independent of $h$. The attained modular width is bounded by $O(h^3)$ even if a decomposition is supplied with the instance. Since Multicolored Clique is W[1]-complete, the reduction proves W[1]-hardness. [Fellows et al., *On the parameterized complexity of multiple-interval graph problems*](https://doi.org/10.1016/j.tcs.2008.09.065).

## 4. An FPT Turing reduction in the other direction

A modular decomposition can be computed in polynomial time. Use binary union and join nodes and substitution nodes with at most $w$ children, where $w$ is the modular width. At each node, compute its complete profile of optimum edge counts by cardinality, bottom up. Suppose a substitution node with adjacency graph $Q$ has $p\le\max(2,w)$ children whose profiles $f_1,\ldots,f_p$ and sizes are already known. To decide whether a target cardinality $k$ reaches at least $e$ edges, ask whether there are counts $a_1,\ldots,a_p$ in the child size ranges such that

$$\sum_i a_i=k,\qquad \sum_i f_i(a_i)+\sum_{ij\in E(Q)}a_i a_j\ge e.$$

Encode this as a finite-domain constraint satisfaction problem. Introduce partial sums for the cardinality equation, a variable for each lookup $f_i(a_i)$ and each product $a_i a_j$, and partial sums for the score. Each relation has arity at most three, and there are $O(p^2)$ variables and constraints. The numerical domain size is at most $n_G^2+1$, where $n_G$ is the graph order, because a feasible selection uses at most $n_G$ vertices and every nonnegative summand and partial score is at most $n_G^2$. The relations can be tabulated in polynomial time with a fixed exponent.

Reduce each of these constraint systems to Multicolored Clique by giving each constraint a color class consisting of its satisfying local assignments. Connect vertices from distinct classes exactly when their assignments agree on their overlapping variables. A clique choosing one assignment per class exists exactly when all constraints can be satisfied together. The parameter of this oracle query is $O(p^2)$. Binary search on $e$ computes each profile entry. There are polynomially many entries across the decomposition, so the whole computation is an FPT Turing reduction to Multicolored Clique with query parameter bounded by a function of $w$. In particular, if FPT = W[1], this yields an FPT algorithm for the original problem. The hardness reduction proves the reverse implication of the equivalence in the opening statement.

## Scope, prior work, and reproduction

Mizutani and Sullivan give FPT algorithms parameterized by neighborhood diversity and by cluster-deletion number. Neighborhood diversity is a stronger restriction than modular width. The clique-width hardness of Broersma, Golovach and Patel concerns a weaker parameter and was the comparison in the original open question. This proof supplies the intermediate modular-width hardness and converse conditional algorithm. [Mizutani and Sullivan, IPEC 2022](https://doi.org/10.4230/LIPIcs.IPEC.2022.23), [Broersma–Golovach–Patel, *Tight complexity bounds for FPT subgraph problems parameterized by clique-width*](https://research.utwente.nl/en/publications/tight-complexity-bounds-for-fpt-subgraph-problems-parameterized-b-2/).

Run `python3 verify.py` for exact tests of the threshold module profiles, the count-vector objective, the grid feasibility encoding, and the quotient constraint systems. `CardinalityArithmetic.lean` checks the arithmetic identities for deficits, interpolation, dummy penalties and square completion. The written proof establishes both reductions for arbitrary inputs.

Two earlier submissions under this catalog ID concern bisections in §7.2. [Specification audit #1252](https://github.com/Okidoki9903/unsolved-science/pull/1252), [local-search dead end #497](https://github.com/Okidoki9903/unsolved-science/pull/497).
