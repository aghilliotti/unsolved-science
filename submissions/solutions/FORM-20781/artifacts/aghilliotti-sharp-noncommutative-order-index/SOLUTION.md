# The worst-case order-index across noncommutative inclines

For each $n\ge2$, the maximum order-index among $n$-by-$n$ matrices over noncommutative inclines with zero and identity is
$$
n(n-1).
$$
The upper bound holds over every such incline and the maximum is attained over a finite noncommutative incline in each order.

## Source and conventions

Han and Li, *Maximum order-index of matrices over commutative inclines*, Linear Algebra and its Applications **420** (2007), 228–234, ask in §5 at p. 234 to compute the maximum order-index over a noncommutative incline. Definition 2.2 gives the order-index of $A$ as the smallest positive $k$ for which $A^{k+d}\le A^k$ for some positive integer $d$. The order on a carrier is $x\le y$ if $x+y=y$, and the order on matrices is entrywise. We retain their zero and identity assumptions. Their Theorem 4.2 gives $(n-1)^2+1$ in the commutative case. The source convention has $n\ge2$. At order one the maximum is $1$, since $a^2\le a$ for every incline element. [Published paper](https://doi.org/10.1016/j.laa.2006.02.044) [Full text](https://citeseerx.ist.psu.edu/document?doi=3ab8cd8ac5e04e1de1c830edef9cc4ded6b55700&repid=rep1&type=pdf)

An incline is an additively idempotent semiring whose products satisfy $xy\le x$ and $xy\le y$. Each matrix-power entry is the sum of the weights of walks of the prescribed length with the prescribed endpoints, using the product in edge order. A walk is allowed to traverse any ordered pair, including a loop. Its retained edges form an **ordered subwalk** if their subsequence is itself a walk with the same endpoints. One may view the empty edge sequence as a walk from a vertex to itself.

Deleting factors without permuting any remaining ones increases the product in the incline order. Indeed, every factor is at most the identity and multiplication is monotone on either side. Consequently, if every length-$L$ walk has an ordered subwalk of length $k$, then $A^L\le A^k$ for every $n$-by-$n$ matrix over every incline under consideration. Han and Li's Lemma 3.3 also selects independent repeated cycles. Their reduction compares edge multiplicities and permits reordering. The modulo-state splice below produces an ordered subwalk.

## Upper bound

Set $k=n(n-1)$ and let $L=k+d$, where $d>0$ is a sufficiently large multiple of $n!$. We will show that every length-$L$ walk $W$ on $n$ vertices has an ordered subwalk of length $k$.

Partition the edges of $W$ into full consecutive blocks of $n$ edges and a final remainder. Each full block contains a contiguous simple directed cycle. To find one, choose a pair of equal vertices at minimum positive separation among the block's $n+1$ vertices. The cycle can be a loop. Record each selected cycle by its edge sequence, together with the starting edge index modulo its length. A cycle of length $\ell$ has at most $n^\ell$ possible initial vertex lists and $\ell$ residues. Thus there are at most $T=\sum_{\ell=1}^n \ell n^\ell$ possible records. It suffices to choose $d$ so that $\lfloor L/n\rfloor > (2k+1)T$. Then $2k+2$ edge-disjoint copies of one simple cycle $C$ of length $\ell$ appear in order, with starts congruent modulo $\ell$.

The available prefix is the segment of $W$ through the last edge of the first distinguished copy. The available suffix is the segment of $W$ starting at the first edge of the last distinguished copy. Leave the $2k$ intervening copies for later. Consider pairs of paths $P,Q$ obtained as edge subsequences of the available prefix and suffix, respectively. Require that $P$ start at the start of $W$, $Q$ end at the end of $W$, and that they meet at a vertex $v$ of $C$. Require also that their total length $r$ be congruent to $L$ modulo $\ell$. These requirements are feasible. Take the full prefix up to the common starting vertex of the first distinguished copy and the full suffix starting at the corresponding vertex of the last distinguished copy, removing the interval between the two congruent start indices.

Choose a pair with minimum total length $r$. Give a vertex occurrence in the concatenation $PQ$ its state $(x,t\bmod\ell)$, where $x$ is the vertex and $t$ is the number of retained edges before that occurrence. Count the splice occurrence once. No state repeats strictly within either part, including its endpoints. Otherwise delete the consecutive closed segment between the two occurrences in that part. The shorter pair is feasible because the segment removed has length divisible by $\ell$. No state whose vertex belongs to $C$ can occur in both parts at distinct times. Otherwise truncate the prefix and suffix at those occurrences and use that vertex as the new splice, again removing a positive multiple of $\ell$. Thus each of the $\ell^2$ states with a vertex on $C$ occurs once at most. Each of the $(n-\ell)\ell$ other states occurs at most twice, once per part. We obtain
$$
r+1\le \ell^2+2(n-\ell)\ell.
$$
The right-hand side is at most $k+\ell$, since
$$
k+\ell-\bigl[\ell^2+2(n-\ell)\ell\bigr]=(n-\ell)(n-\ell-1)\ge0.
$$
Because $r\equiv L\equiv k\pmod\ell$, this implies $r\le k$.

It remains to insert exactly $(k-r)/\ell$ copies of $C$ rotated to the splice vertex $v$. An ordered pair of reserved copies permits one such insertion. Use the suffix of the first copy from $v$ to its anchored endpoint, then the prefix of the next copy from that anchor to $v$. Empty segments at the anchor are allowed. The reserved copies are disjoint from the available prefix and suffix. The requested number of insertions is at most $k$, and there are $2k$ reserved copies in order. The result is an ordered subwalk of length $k$ with the original endpoints. This proves the universal order-index upper bound.

## Words establishing sharpness

Set $h=k-1=n(n-1)-1$. For every positive integer $d$ we give a walk of length $h+d$ with no ordered subwalk of length $h$ joining the same endpoints. Use vertices $0,\ldots,n-1$ and the directed cycle whose edges advance one step modulo $n$.

If $n$ does not divide $d$, follow the cycle for $h+d$ steps from $0$. Since all retained edges would be advances as well, a length-$h$ subwalk from $0$ must have a different endpoint.

If $n$ divides $d$, start at $0$, proceed along advances and take one loop at each of the vertices $n-1,n-2,\ldots,1$ in this chronological order. Advance from the last loop back to $0$. Every successive interval between these loop vertices, including the legs from and to $0$, requires $n-1$ advances. Thus there are exactly $n(n-1)$ advances and $n-1$ loops, giving length $n^2-1=h+n$. Append $d/n-1$ full turns along the cycle. Any selected walk from $0$ back to $0$ must use a multiple of $n$ advances. If it has length $h\equiv n-1\pmod n$, it must retain all $n-1$ loops. The retained advance segments then require at least $n(n-1)$ steps, already larger than $h$. This excludes an ordered subwalk of length $h$.

These missing subwalks give failures of the incline inequality with a **single** matrix, for all $d$. One realization uses all subsequence-upward-closed languages over the alphabet of $n^2$ ordered edges. Addition is union and multiplication is concatenation, with zero the empty language and identity the full language. Concatenation preserves upward closure because any longer supersequence of a concatenated word can be split into two supersequences of its factors. Products are subsets of each factor. Let the $(u,v)$ entry be the upward closure of the single letter $(u,v)$. The $(i,j)$ entry of its $t$-th power consists of the words containing a length-$t$ walk from $i$ to $j$ as an edge subsequence. The exhibited longer walks disprove $A^{h+d}\le A^h$ for every $d>0$. If $A^{t+d}\le A^t$ held at any positive $t<h$, then right multiplication by $A^{h-t}$ would give $A^{h+d}\le A^h$ by entrywise monotonicity of matrix multiplication. Hence the matrix has order-index at least $h+1=k$.

## A finite extremizer

There is also a finite incline realization. Let $H=\max(2,h)$ and let $P$ be the poset of subsets of $\{0,\ldots,H\}\times\{0,\ldots,n-1\}$, ordered by inclusion. For an edge $e=(u,v)$ let
$$
F_e(S)=S\cup\{(r+1,v)\mid (r,u)\in S,\ r<H\}.
$$
This is a monotone extensive map on $P$. Given a monotone extensive map $F$, put $R_F=\{(S,T)\mid F(S)\subseteq T\}$.

Take the finite incline of all relations $R$ contained in the inclusion order on $P$ that are downward closed in the source and upward closed in the target. Union is addition and composition in traversal order is multiplication. The zero is empty and the identity is the inclusion relation. Closure under composition follows from monotonicity of the two closure conditions and transitivity of inclusion. If $(S,T)$ is in $R\cdot U$, its intermediary $V$ has $S\subseteq V\subseteq T$. Upward closure yields $(S,T)\in R$ and downward closure yields $(S,T)\in U$. Distributivity and associativity are the usual laws of relational composition. The relation associated with every $F_e$ lies in this incline, and $R_F\cdot R_G=R_{G\circ F}$ because $G$ is monotone and the intermediary may be taken to equal $F(S)$.

Define $A_{uv}=R_{F_{(u,v)}}$. Applying the edge updates of a word to $S_i=\{(0,i)\}$ computes exactly the lengths and endpoints, up through $H$, of ordered subwalks starting at $i$. This follows by induction on the letters, according to whether a selected subwalk uses the last letter. If a witness walk $W$ goes from $i$ to $j$ and omits every length-$h$ subwalk to $j$, let $T$ be the full ground set of profile pairs except $(h,j)$. Then $(S_i,T)$ appears in the coefficient for $W$ in $(A^{h+d})_{ij}$ and does not appear in any coefficient in $(A^h)_{ij}$. This gives the same sharp lower bound over the finite incline. The incline is noncommutative in every order $n\ge2$. From the initial profile $\{(0,0)\}$, reading $(0,1)$ followed by $(1,0)$ adds $(2,0)$, and the reversed word does not. Since $H\ge2$, their product relations are distinct.

This determines the worst case across all noncommutative inclines. Maxima over particular fixed carriers can be smaller. For example, use the four monotone maps $(0,0,0),(0,0,1),(0,1,1),(0,1,2)$ on the chain $0<1<2$, with pointwise maximum and composition. This is a noncommutative incline whose maximum at order three is $5$. The exact optional census in `fixed4.cpp` checks all $4^9$ matrices. For each it iterates powers until the first repeat. Before the first repeated power, this includes every potentially relevant later value for the first exponent admitting a comparison. The first repeated power itself ensures that a comparison exists.

## Verification

`Proof.lean` formalizes the full all-order extremum over unital noncommutative inclines. Its main theorem is `InclineIndex.sharp_noncommutative_order_index`. It proves the universal order-preserving walk bound, transfers it to semiring matrix powers, constructs a noncommutative upward-language incline that attains the bound, and excludes every smaller exponent. The finite relation carrier is an additional written construction. Run the pinned Lean verifier from the repository root.

```sh
python tools/lean_check.py --require-compile submissions/solutions/FORM-20781/artifacts/aghilliotti-sharp-noncommutative-order-index/Proof.lean
```

From the artifact directory, `python3 verify.py` checks exactly reconstructed ordered index lists and independent bitset comparisons on finite controls. It exercises 1,995 lower examples, 531,457 exhaustive small-order upper cases, and 108 long upper constructions covering cycle lengths 1 through 10. Run `g++ -O3 -std=c++20 fixed4.cpp -o /tmp/incline-fixed4 && /tmp/incline-fixed4 3` for the fixed-carrier census.
