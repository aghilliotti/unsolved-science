# Cofinite edge Mostar spectra at each cyclomatic number at least four

For every fixed integer $c\ge4$, every sufficiently large integer is the edge Mostar index of a finite connected simple graph with cyclomatic number $c$. This proves the remaining cases of Alex and Gutman’s Conjecture 4.2, the cofinite part of the inverse edge Mostar direction in Alex and Das, Section 3. Alex, Indulal and Mulloor prove the case $c=3$ and identify $c\ge4$ as open. The exact finite exception sets are separate.

[Alex and Gutman, Conjecture 4.2](https://toc.ui.ac.ir/article_28370_51c895d69818c2de0da1e802df55988a.pdf#page=12) · [Alex and Das, Section 3](https://www.mdpi.com/2073-8994/17/2/291#sec3-symmetry-17-00291) · [Alex, Indulal and Mulloor, pp. 434, 441–442 and 446](https://comb-opt.azaruniv.ac.ir/article_14814_caa36049df97270db13f5d07e3dd4104.pdf)

For vertices $u$ and edges $e=xy$, set $d(u,e)=\min(d(u,x),d(u,y))$. The signed imbalance of the oriented edge $uv$ is $\sum_e\operatorname{sgn}(d(v,e)-d(u,e))$, with $\operatorname{sgn}(0)=0$. The edge Mostar index is the sum of the absolute values of these imbalances. In any cycle the signed imbalance of each edge is zero by reflection.

## Projection onto a cycle

Replace a two-edge path on a cycle by $q$ internally disjoint two-edge paths with the same ports. The midpoint vertices all project to the original midpoint. Call this a fan of size $q$. Adding an internal edge between two of the fan’s midpoints preserves all distances between vertices representing different cycle positions. The internal chord itself has imbalance zero, since the two midpoints it joins can be interchanged by a graph automorphism.

Give each cycle edge a weight equal to its multiplicity in the expanded graph. For an oriented spoke with its terminal as the preferred endpoint, its signed imbalance is the weighted cycle imbalance, plus $2(q-1)$, plus the sign of the contribution of any added chord. To see the correction, compare to the two projected edges of another two-edge path in the same fan. The edge at the same terminal changes from a tie to a vote for the terminal. The edge at the other terminal changes from a vote for the midpoint to a tie. Both corrections hold also when the two midpoints in question are joined by a chord. Any edge in a different fan or on the unaltered cycle has exactly its projected vote. The chord votes as the vertex corresponding to its common midpoint position. Unaltered cycle edges receive exactly their weighted cycle votes, along with the chord’s vote.

## Even cyclomatic number

Let $c=2r+2$ with $r\ge1$. Between successive ports of a path of length $2r$ replace each disjoint two-edge cell by a size-two fan. Use two copies of this chain, with connectors of lengths $L$ and $L-d$ from one chain’s ports to the other’s. Put a single internal chord at one midpoint pair in the second chain. The graph has cyclomatic number $1+2r+1=c$. Take $L\ge4$.

For $d=0$, the base cycle is even and the two chains start at antipodal cycle positions. Paired extra weights in the two chains give opposite votes and cancel for every cycle edge. The chord votes with magnitude one on every cycle edge. There are $2L$ unaltered cycle edges. There are $8r$ fan spokes, each of which contributes its correction of two plus its chord vote in the outward, terminal-pointing orientation. The chord votes cancel in opposite pairs of spokes. The index is $2L+16r$.

For $d=1$, write the odd base cycle length as $2H-1$ with $H=L+2r$, orient its edges forward and number them starting at the entrance to the first chain. The two chains occupy slots $0,\ldots,2r-1$ and $H-1,\ldots,H+2r-2$. For an edge at $i$, a slot with offset $1,\ldots,H-1$ votes for its forward endpoint, an offset $H,\ldots,2H-2$ votes for its rear endpoint, and offset zero ties. Every pair of extra weights at $j,j+H-1$ cancels, except on the edges having precisely those indices. Thus the weighted base imbalance is $-1$ in the first chain and $+1$ in the second, measured towards the rear endpoint, and zero on unaltered edges. Within each fan the two outward orientations are opposite, so the sum of those base imbalances over spokes is zero.

The chord votes with magnitude one on every unaltered edge. Its only tied edge is the antipodal edge of its midpoint, which lies inside the first chain. Over the two outward orientations of each fan its votes cancel, except for the chord’s own fan, where both are $-1$, and the antipodal fan, where one is zero and the other is $+1$. Each slot has two copies. Every spoke’s outward signed imbalance is nonnegative, since the correction is two and each of the other contributions has magnitude at most one. Summing gives index $(2L-1)+16r+2(-2+1)=2L+16r-3$. These families cover all sufficiently large integers of both parities.

## Odd cyclomatic number

Let $c=2p+1$ with $p\ge2$. Join a fan of size $p$ (side A) to a fan of size $p+1$ (side B) by two connectors of lengths $L$ and $L-2$ between their corresponding ports. In the first family join two midpoints of A by one edge. In the second family instead attach a new vertex to port $A_0$ and a midpoint $u$ of A, forming a triangle at the spoke $A_0u$. Either extension raises the cyclomatic number by one, giving $1+(p-1)+p+1=c$. Both families have port distance two within each side.

### The index grows by two per step

For a fixed side and an internal oriented edge $uv$, the votes of the two long paths contribute a signed affine function of $L$ whose slope is

$$\operatorname{sgn}(d(A_0,v)-d(A_0,u)) + \operatorname{sgn}(d(A_1,v)-d(A_1,u)),$$

with ports of the appropriate side. In either connector, number its vertices from the side containing $u$. The two routes to a vertex at position $i$ have lengths $i+d_0$ and $2L-i+d_1$, where $d_0,d_1$ are the distances from the two local ports to $u$, with the first port the native one. The route from the other port uses the other connector and the length-two path inside the far side. Thus the distance from $u$ to the connector edge from $i$ to $i+1$ is

$$\min(i+d_0,\ 2L-i-1+d_1).$$

Since $|d_0-d_1|\le2$, the first expression wins for $i\le L-2$. The only possible exceptional vote is the last edge of the longer connector. Substituting $i=L-1$ shows that both terms in its distance share the same additive $L$, so its vote is constant. Shortcuts via the long connectors cannot shorten within-side distances once $L\ge8$. Distances between an endpoint in A and a target edge $e$ in B have the form

$$L+\min\{d(u,A_0)+d(B_0,e),\ d(u,A_1)+d(B_1,e)-2\}.$$

Their votes are constant as $L$ varies. The signed vote sum for each internal edge is $L s_0+(L-2)s_1+E$, where $s_0,s_1$ are the two port signs and $|E|\le m_A+m_B+2$ accounts for internal votes and the one possible correction. Thus the constant term after collecting the $L$-terms has magnitude at most $m_A+m_B+4\le4p+8$. For $L\ge4p+9$, the absolute imbalance has slope $|s_0+s_1|$ for each of the sides and edges used here, for which $s_0+s_1$ belongs to $\{-1,0,1\}$.

For a target edge in one side, take $d_0,d_1$ in the two-route vertex formula to be the distances from the ports to that edge. Along a connector numbered from the target’s side, every vertex through position $L-2$ uses its native route. Thus all edges of the shorter connector and all but the first and last two edges of the longer connector have a vote towards A from every edge in A and towards B from every edge in B. Votes from target edges on the connectors themselves agree with those in a reference cycle obtained by replacing each side with its length-two short path. The full reference imbalance is zero. Subtracting the four internal votes of that cycle and restoring the votes from the actual sides gives bulk absolute imbalance $|m_A-m_B|$. The exceptional connector-edge imbalances are constant because the two-route comparison at distance one or two from a far port has both candidate distances equal to $L$ plus a fixed term. The longer and shorter bulk counts both increase by one at each step, so the total slope from connector edges is $2|m_A-m_B|$.

In the twin-chord family, $m_A=2p+1$ and $m_B=2p+2$. All fan spoke gradients are opposite at the two ports, and the chord gradients are both zero. This gives total slope two. In the triangle family, $m_A=m_B=2p+2$. The original fan spoke gradients still cancel. Each new triangle edge has one tied port and one strictly preferred port, so contributes absolute slope one. The total slope is again two.

### The two progressions have opposite parity

For an integer sum of signed votes the absolute value is congruent modulo two to the number of untied votes. The projection argument shows that the total index of the unextended two-fan graph is even. Indeed, within-fan corrections are even, and the oriented cycle vote matrix is skew-symmetric, so each pair of opposite entries cancels after weighting by the two edge multiplicities.

Adding the twin chord flips the parity at every prior edge, since the base cycle is even and distances from any vertex to the two successive endpoints of a base edge differ by one. The prior graph has an even number of edges, and the chord itself has zero imbalance. The twin-chord family therefore has even index.

For the triangle extension, put $a=A_0$ and let $w$ be the new vertex. For an old vertex $v$, distances from $v$ to the two new edges $aw,uw$ equal distances to $a,u$, respectively. Thus each new edge gives an untied vote to each old edge, because the old graph is bipartite. The sum of old-edge contributions keeps its parity. For an old target edge $e$, $d(w,e)=1+\min(d(a,e),d(u,e))$. Exactly one new edge receives an untied vote from $e$ when $d(a,e)\ne d(u,e)$, and two when the distances tie. The cross votes between the new edges contribute an even number. The change in total parity is thus the parity of the old contribution of $au$.

In the even cycle projection the two tied slots for $au$ are its own slot and its opposite slot. Number the slots from $A_0$ going through the midpoint of A, the shorter connector, the midpoint of B, and then the longer connector. A’s slots are $0,1$, and B’s are $L,L+1$. The base cycle has length $2L+2$, so slot $0$ and its antipode $L+1$ have weights $p$ and $p+1$. The old total number of edges is even. Excluding these two unequal-parity weights leaves odd parity, and the within-fan correction is even. The old contribution of $au$ is odd, which proves that the triangle family has odd index.

Both odd-$c$ families therefore have index $2L+$ a fixed integer for every $L\ge4p+9$, with one even offset and one odd offset. Starting at that threshold, the exact index can be computed from the finite graph and subsequent values increase by two. Together with the two even-$c$ formulas this proves cofiniteness for every $c\ge4$.

## Reproduction

Run `python3 verify.py` in the artifact directory for the exact shortest-path checks on 378 concrete graphs. `CycleVotes.lean` checks the two cyclic pairing identities, the local correction’s nonnegativity, the odd pair’s parity, and the native-route and absolute-step arithmetic. The written proof identifies graph distances and votes with these formulas and proves the all-$c$ construction.
