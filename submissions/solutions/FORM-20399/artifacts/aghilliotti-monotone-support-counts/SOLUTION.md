# Monotone support counts of nonnegative matrix powers

Xingzhi Zhan's [Problem 23 in §18](https://www.scribd.com/document/228531118/matrix-theory) asks which sign patterns of square, entrywise nonnegative matrices give a nondecreasing sequence of positive-entry counts, starting at the first power. We also treat the nonincreasing variant raised immediately afterward. Qimiao Xie's [2018 paper](https://doi.org/10.1186/s13660-018-1833-5) states the original question explicitly and settles special cases.

We give an exact characterization by strongly connected components and entry and exit residues, a polynomial-length transient check, and a rational identity. Recognition in either direction is coNP-complete even when every cyclic strongly connected component is a directed cycle. The result applies to all square sign patterns of nonnegative matrices.

## Static criterion

Let $G$ have $n$ vertices, with edge $i\to j$ for each positive $A_{ij}$. Write $F(k)$ for the number of ordered pairs joined by a walk of length exactly $k$. Nonnegative matrix multiplication has no cancellation, so $F(k)$ equals the number of positive entries in $A^k$, for every $k\geq 1$ and every matrix of this pattern.

Set $K=\max(1,6n^2)$. In each strongly connected component $C$ containing a directed cycle choose an anchor $v_C$. Let $d_C$ be the gcd of directed cycle lengths in $C$. For each ordered pair $i,j$, form a set $\mathcal R_{ij}$ of pairs $(a,d_C)$, where $0\le a<d_C$. Include a pair when a walk from $i$ to $v_C$ followed by one from $v_C$ to $j$ can have total length congruent to $a$ modulo $d_C$. Allow a walk of length zero. Compute the entry and exit residues independently by reachability on $V(G)\times\mathbb Z/d_C\mathbb Z$. There are at most $n$ classes in each $\mathcal R_{ij}$, because $d_C\le |C|$. Write $L=\operatorname{lcm}_C d_C$, with $L=1$ in the absence of a cyclic component.

For each $i,j$, use inclusion-exclusion on the classes in $\mathcal R_{ij}$. Intersect classes by the generalized Chinese remainder theorem (CRT), discarding empty intersections. This gives an integer combination of single class indicators representing the union indicator. Sum these combinations over all $i,j$ and subtract $F(K)$ copies of the full class $(0,1)$. Combine duplicate terms to obtain integers $w(a,d)$ of finite support. Every $d$ that occurs divides $L$.

For $u=(a,d)$ and $u'=(b,e)$ define
$$
 C(u,u')=
 \begin{cases}
   1/\operatorname{lcm}(d,e),& a\equiv b\pmod{\gcd(d,e)},\\
   0,&\text{otherwise}.
 \end{cases}
$$
The requested nondecreasing patterns are exactly those satisfying both conditions
$$
 F(1)\le F(2)\le\cdots\le F(K)
 \qquad\text{and}\qquad
 \sum_{u,u'}w(u)w(u')C(u,u')=0.
$$
Reverse the finite chain of inequalities to recognize nonincreasing patterns. Inclusion-exclusion can take exponential time. The rational test uses the component residue description and avoids constructing Boolean powers through a full common period.

### Exactness of the tail description

Fix a cyclic component of size $s$, period $d$, and anchor $v$. For each $u$ in it choose shortest routes from $v$ to $u$ and back, of lengths $a_u,b_u\le s-1$. Use the positive lengths among
$$
 a_u+b_u\quad(u\text{ in the component}),\qquad
 a_u+1+b_z\quad(u\to z\text{ in the component}).
$$
These are lengths of actual closed walks at $v$, at most $2s-1$. Their gcd is $d$. Each is divisible by $d$, since every positive closed walk is a concatenation of directed cycles at the level of lengths. Conversely, for a directed cycle, subtract the sum of its $a_u+b_u$ from the sum of $a_u+1+b_z$ over its edges. The result is the cycle length. The gcd of the listed positive lengths therefore divides every cycle length.

After dividing the lengths by $d$, let $g$ and $M$ be their minimum and maximum. Their residues generate the additive group modulo $g$ and generate it using nonnegative sums since the group is finite. For each residue, a shortest path from zero in the residue Cayley digraph uses at most $g-1$ edges. It yields a nonnegative sum at most $(g-1)M$. By adding copies of $g$, every integer of that residue at least $(g-1)M$ is realizable. After multiplying by $d$, every multiple of $d$ at least $(2s-1)^2/d$ is consequently a realizable closed walk length at $v$.

Each reachable residue in the entry or exit product graph has a route of length at most $nd-1$ by deleting repeated product states. If $(a,d)\in\mathcal R_{ij}$ and $k\ge K$ with $k\equiv a\pmod d$, choose entry and exit walks of combined length at most $2(nd-1)$. The unused length is a multiple of $d$ and at least $(2s-1)^2/d$, since $s,d\le n$ and $k\ge6n^2$. Pad at the anchor. Conversely, a walk of length at least $K$ repeats a vertex $u$ and therefore meets a cyclic component. At $u$ insert a detour to its anchor and back within that component. Its length is divisible by the component period. Splitting the resulting walk at the anchor shows that $k$ has a residue from $\mathcal R_{ij}$. The zero-order matrix has identically zero count directly.

It follows that $F$ is periodic from $K$, with period $L$. A monotone periodic tail must be constant. The signed combination of indicators is $F(k)-F(K)$ for $k\ge K$. The quantity $C(u,u')$ is the mean of the product of the two class indicators over $L$ consecutive integers. The rational test is therefore the mean square of the centered count over one period. It vanishes exactly when every tail value equals $F(K)$. The chain includes $K-1\to K$, while the mean square covers $K\to K+1$.

### Irreducible patterns

For a strongly connected support digraph containing a cycle, label its cyclic classes $V_0,\ldots,V_{d-1}$ by the residue modulo $d$ of walk length from an anchor. This label is well-defined because two walks to the same vertex can be followed by a common return path, giving two closed lengths divisible by $d$. Every edge goes from $V_j$ to $V_{j+1}$. Each residue occurs by following a directed cycle of length divisible by $d$. Put $n_j=|V_j|$. From the single-anchor tail result,
$$
 F(k)=\sum_{j=0}^{d-1} n_j n_{j+k\bmod d}\qquad(k\ge K).
$$
The difference between the residue-zero and residue-one counts is
$\tfrac12\sum_j(n_j-n_{j+1})^2$. Hence the nondecreasing criterion reduces to equal cyclic class sizes and $F(1)\le\cdots\le F(K)$. For the nonincreasing criterion the class sizes must again be equal. Then $F(1)$ is at most the constant tail, because all edges connect successive classes, and a nonincreasing sequence forces equality. This occurs exactly when every successive ordered pair of classes is connected by all possible edges in the forward direction. Conversely those complete layers with equal sizes make every count constant. The single vertex without a loop gives a zero sequence.

## Complexity and cycle construction

Membership in coNP follows from a descent certificate for the nondecreasing problem or an ascent certificate for the reverse variant. If monotonicity fails, it fails at some transition $k\to k+1$ with $1\le k<K+L$. Since $L\le\prod_C d_C\le2^n$, the exponent has polynomial bit length. Compute the two Boolean matrix powers by repeated squaring.

For hardness begin with a CNF formula with clauses of length at most three. Give each variable a distinct prime modulus $p_i$. The residues 0 and 1 encode truth values. Include two unused variables to ensure a prime greater than 2 without changing satisfiability. Cover integers whose residues contain a non-bit, and integers whose residues make some clause false. Invalid residues are single prime-modulus classes. A nontautological clause gives one class modulo a product of at most three distinct primes. Duplicate literals impose the same requirement, and a tautology contributes no class. An empty clause covers all integers. By the CRT every residue vector occurs, so the union $U$ is full exactly when the formula is unsatisfiable. It is always nonempty due to the invalid residues. The first $m$ primes are bounded polynomially in $m$, making both the number of classes and their moduli polynomial in the input length. This is the classical Stockmeyer–Meyer congruence-cover construction.

Make one directed cycle of length $d$ for each distinct modulus and number its vertices modulo $d$. Add a common source $s$ and sink $t$. Give each cycle one exit edge from position zero to $t$ and one entry edge from $s$ to position $-a\bmod d$ for each covered residue $a\bmod d$. A cycle of length one has a loop. At every $k\ge1$, a cycle vertex reaches exactly one vertex in its own cycle. Exactly one vertex of each cycle reaches $t$ at length $k$. The source-to-cycle destinations are a translate of that cycle's entry set, so their count is also constant. The only other possible ordered pair is $(s,t)$. It is absent at length 1 and present at length $k\ge2$ exactly when $k-2\in U$. Thus $F(k)$ is a constant plus this indicator. For the nonincreasing problem add the edge $s\to t$, which changes the indicator at $k=1$ to one and affects no later powers.

In either construction an everywhere monotone sequence requires a constant periodic binary tail. As $U$ is nonempty, this occurs exactly when $U$ is full. The first-power count has the correct inequality in each construction when the tail is all ones. These are polynomial-time many-one reductions from 3-CNF unsatisfiability. Their Boolean adjacency matrices qualify as real nonnegative input patterns.

## Prior work and verification

- [Zhan's survey](https://www.scribd.com/document/228531118/matrix-theory) gives the unrestricted problem and the reverse variant. [Xie 2018](https://doi.org/10.1186/s13660-018-1833-5) covers extremal support sizes, [Filipovski 2021](https://repozitorij.upr.si/IzpisGradiva.php?id=15267) gives an alternate proof, and [Brower et al. 2020](https://journals.calstate.edu/pump/article/view/2233) treats the small-support setting. [Rodríguez Galván, Ponomarenko and Sabio 2021](https://doi.org/10.2140/involve.2021.14.703) treat five positive entries and [Lu 2025](https://doi.org/10.1088/1742-6596/3119/1/012038) treats term ranks one and two. The simultaneous residue-count test and complexity result here address all square patterns.
- Ultimately periodic descriptions of unary path languages are classical. See Chrobak's unary automata theorem and [To's correction](https://doi.org/10.1016/j.ipl.2009.06.005). The anchor proof gives the explicit cutoff and a common graph representation. The rational identity checks constancy of the total count even when individual pairs turn on and off at different residues.
- Stockmeyer–Meyer's *Word Problems Requiring Exponential Time* (1973), §6, gives the congruence-cover construction. See the [explicit account by Nguyen and Pak in Appendix A](https://www.math.ucla.edu/~pak/papers/hard_presburger3.pdf). Our graph construction isolates its effect to the number of reachable ordered pairs by making all but one pair category contribute a constant.

Run `python verify.py` from this artifact directory. The implementation uses exact Boolean operations and rational arithmetic. The controls compare all 531 Boolean sign patterns of order at most three with literal powers until their first repetition and check the residue set of every ordered pair in the certified tail. They also compare 170 formulas with independent truth tables in both directions and verify a 60-vertex example whose first descent is between powers 510510 and 510511. The latter first-descent claim follows from the moduli and the cycle construction, and exact powering tests both indicated exponents.

The written proof gives the cutoff, the CRT identity and the reductions. Lean proves the matrix-power support and exact-length walk equivalence, the matrix monotonicity criterion once the table represents the tail, and the integer bilinear expansion of its second moment. The existence of the graph-derived residue tables and the rational CRT evaluation are proved in the manuscript. The executable controls independently exercise the graph and reduction predicates.
