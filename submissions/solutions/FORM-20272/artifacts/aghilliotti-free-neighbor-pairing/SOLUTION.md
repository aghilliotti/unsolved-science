# The free-neighbor pairing parameter is polynomial-time computable

Problem 3.1 of Baogang Xu's *Graph Partitions: Recent Progresses and Some Open Problems* (2016), printed p. 11, asks whether one can compute $r(G)$ in polynomial time. The answer is yes. The algorithm also constructs a maximum matching attaining $r(G)$ and the corresponding disjoint pairs. [Source paper](https://ccj.pku.edu.cn/Article/DownLoad?id=331171340&type=ArticleFile)

Throughout, $G=(V,E)$ is a finite simple undirected graph. For a maximum matching $M$, a vertex $u$ uncovered by $M$ has a *free neighbor* $x$ if $xy$ belongs to $M$, $ux$ is an edge and $uy$ is absent. Let $F_M(u)$ be the set of its free neighbors. The parameter $r(M)$ is the maximum number of disjoint pairs of uncovered vertices with unequal sets $F_M$. Define $r(G)$ to be the maximum of $r(M)$ over all maximum matchings.

## 1. Pairing for a fixed matching

Let $d$ be the **deficiency**, the number of uncovered vertices in any maximum matching. If $d=0$ the answer is zero. For $d>0$, write $h(M)$ for the largest number of uncovered vertices sharing the same set $F_M$. Then

    r(M) = min(floor(d/2), d - h(M)).

Indeed, each pair uses two vertices and at least one from outside a largest group. If some group has size greater than the ceiling of $d/2$, pair each vertex outside it with a distinct vertex of the group. Otherwise list the groups contiguously in any order in positions $0$ through $d-1$. For each $i$ from zero to one less than the floor of $d/2$, pair position $i$ with position $i$ plus the ceiling of $d/2$. A group has at most the ceiling of $d/2$ positions, so it cannot contain both positions of one pair. Thus it suffices to minimize $h(M)$.

## 2. Which sets of free neighbors are possible?

Use the Gallai–Edmonds decomposition. The set $D$ consists of vertices that some maximum matching leaves uncovered. Let $A$ consist of neighbors of $D$ outside of $D$, and let $C$ contain the remaining vertices. Write $q$ for the number of connected components of $G[D]$, and use $H$ for the vertex set of such a component. The decomposition theorem says that $G[C]$ has a perfect matching and each $G[H]$ is factor-critical. Every maximum matching has exactly these parts.

- A perfect matching of $G[C]$.
- A near-perfect matching of each $G[H]$, leaving one vertex in $H$ uncovered within the component.
- One edge for every $a$ in $A$, joining $a$ to the uncovered vertex of a distinct component.

A factor-critical graph has a perfect matching after deletion of any one vertex. Conversely, assembling the three displayed parts, with distinct components assigned to all vertices in $A$, always gives a maximum matching because it gives the same number of edges as a maximum matching in the theorem. Thus $d=q-|A|$. The decomposition is computable in polynomial time. Test whether $u$ belongs to $D$ by checking whether the maximum matching size stays the same after deleting $u$. [Gallai–Edmonds statement](https://kostochk.web.illinois.edu/math581/581Lec6-F23.pdf)

Let $u$ be the uncovered vertex of a component $H$ that receives no matching edge from $A$. All neighbors of $u$ lie in $H$ or $A$. If $u$ is adjacent to $a$ in $A$, the matching partner of $a$ lies in a component of $G[D]$ different from $H$ and therefore has no adjacency to $u$. Consequently every neighbor of $u$ in $A$ is free. The only other free neighbors of $u$ arise from edges of the near-perfect matching inside $H$. Thus $F_M(u)$ is the union of $N_G(u)$ intersected with $A$ and a set of internal free neighbors contained in $H$.

A profile with a nonempty internal set differs from all other uncovered profiles. Any member of the internal set lies in $H$ and there is only one uncovered vertex in $H$. No uncovered vertex of another component has a neighbor in $H$.

For each component, test whether an internal free neighbor can occur and store the first witness if so. Enumerate distinct vertices $u,x,y$ of the component with edges $ux$ and $xy$ and without edge $uy$. Such a triple gives a witness exactly when deleting the three vertices leaves a graph with a perfect matching. Add $xy$ to this matching, leave $u$ uncovered, and $x$ is an internal free neighbor. Conversely, every internal free neighbor yields such a triple by taking its matching partner for $y$. This uses polynomially many perfect matching tests. The singleton case has no triple.

If a component can produce a nonempty internal set, we may insist that it does so whenever it has an uncovered vertex. Replace its near-perfect matching by the stored witness. Other uncovered vertices have no neighbors in this component, so their profiles remain the same. The new profile forms a group of one. Hence the largest group size cannot increase. For this component use a single label unique to it, with its stored witness. For a component with no internal free-neighbor witness, its available labels are the sets of neighbors in $A$ of vertices $u$ in the component. Every such label is attainable by factor-criticality. These shared labels are indexed by actual subsets of $A$.

## 3. An exact flow test

Fix a positive integer $h$. Create a source, a node for every component $H$, a node for each vertex of $A$, a node for each available label, a collector and a sink. All arcs below are directed.

- Send at most one unit from the source to each component node.
- Send at most one unit from a component to a vertex of $A$ if the vertex has a neighbor in the component. Send at most one unit from a component to each of its available labels.
- Send at most one unit from each node of $A$ to the sink. Send at most $h$ units from each label to the collector, then at most $d$ units from the collector to the sink.

Test whether the maximum flow has value $q$. If so, choose an integral such flow. Every component sends one unit to one destination. The last arcs into the sink have total capacity $|A|+d=q$, so every vertex of $A$ receives one component and exactly $d$ components go to labels. For each assignment to $A$, choose a neighboring vertex in the assigned component as the internally uncovered vertex, match it to the vertex of $A$, and choose the internal near-perfect matching. For each label assignment use the stored private witness or leave a vertex with the assigned shared label uncovered and match the rest. Include a perfect matching of $G[C]$. Section 2 shows that this assembles a maximum matching and every group of uncovered profiles has size at most $h$.

Conversely, if $h(M)$ is at most $h$ for some maximum matching, first replace the internal matchings of unassigned components that can produce private profiles as above. Route each assigned component to its matching endpoint in $A$, and each unassigned component to the corresponding label. This gives a full integral flow and respects every capacity. The flow test is therefore equivalent to existence of a maximum matching with $h(M)$ at most $h$.

The smallest feasible $h$ is found by binary search from 1 to $d$ when $d>0$. Apply Section 1 to a matching reconstructed from a corresponding flow. Equivalently, to test whether $r(G)$ is at least a positive integer $t$, first require $2t$ to be at most $d$, then run the flow test for $h=d-t$. The network has polynomially many vertices and arcs and integral flow value at most $|V|$, so residual breadth-first augmentations suffice. Together with the matching tests this proves polynomial running time.

## 4. Reproducing the computation

The standalone Python solver uses only the standard library. It implements general-graph cardinality matching with Edmonds's blossom search and constructs the flow and matching witnesses.

```sh
python3 solve.py <<'EOF'
{"order":8,"edges":[[0,1],[0,2],[0,3],[4,5],[4,6],[4,7]]}
EOF
python3 verify.py
```

The sample has two disjoint stars of order four. The solver returns a maximum matching of two edges and two disjoint unequal-profile pairs. The independent exhaustive comparator in `verify.py` generates maximum matchings by branching on the first remaining vertex, calculates free neighbors directly from edge endpoints, and finds the largest pairing by a separate subset recurrence. It checks all 33,868 labeled graphs of order at most six, including 3,810 whose $r(M)$ varies across maximum matchings. It also checks 240 fixed-seed graphs of orders seven through twelve and two targeted examples. The calculations use exact integers and validate the witnesses on these inputs. The written proof in Sections 1–3 establishes correctness and polynomial running time for arbitrary finite graphs. The accompanying Lean file checks the profile decomposition, separation by an internal free neighbor, the load bound under replacement, equality of class sizes under relabeling, and the sink-capacity count.

## Prior work and scope

Lee, Loh and Sudakov introduce free neighbors and tight components in §3.1 of *Bisections of graphs* and use unequal-profile pairing in their bisection proof. In their terminology, a component of $G[D]$ is tight precisely when it fails the internal-witness test, since factor-criticality is already guaranteed. Xu's survey records polynomial computability for a fixed matching. The new step uses the Gallai–Edmonds structure of all maximum matchings and solves the simultaneous exposure and component-assignment problem by a flow feasibility test at each threshold. This resolves Problem 3.1. [Lee–Loh–Sudakov, §3.1](https://people.math.ethz.ch/~sudakovb/bisection.pdf#page=7)

Xu and Yu's 2014 *On Judicious Bisections of Graphs* uses the same numerical objective in §7 after (7.5). For each choice of two deleted vertices, their first maximization objective is the matching number plus the maximum number of unequal-profile pairs in the remaining graph. Their proof chooses a maximizer and then uses a second criterion involving degrees of unpaired vertices. The algorithm here computes the first objective for any input graph. [Xu–Yu author's manuscript](https://yu.math.gatech.edu/Papers/bisection7.pdf#page=31) · [Published paper](https://doi.org/10.1016/j.jctb.2014.01.004)
