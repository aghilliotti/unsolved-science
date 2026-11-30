# Exact sub-Ramsey numbers for rainbow three-term progressions

For an integer $k\ge1$, let $s(k)$ be the least positive $n$ such that every coloring of $[n]$ whose color classes have size at most $k$ contains a rainbow three-term arithmetic progression. This is Problem 25 on p. 359 of Bang-Jensen and Toft's conference problem list, attributed to Alon, Caro and Tuza. For $k=8a+b$ with $0\le b<8$, the answer is
$$
s(k)=17a+d_b,\qquad
(d_0,\ldots,d_7)=(2,3,5,8,10,12,14,16),
$$
with $s(3)=9$ and $s(7)=17$. These two values differ by one from the displayed periodic formula. [Problem 25](https://doi.org/10.1016/0012-365X(92)90616-N) [Full-text mirror, p. 359](https://www.academia.edu/93033730/Unsolved_problems_presented_at_the_Julius_Petersen_Graph_Theory_Conference)

Axenovich and Martin's Theorem 6 determines the answer via a period-17 coloring for $n\ge2600$. Conlon, Jungić and Radoičić independently prove the same periodic formula for $k\ge603$ in their Theorem 4. Axenovich and Martin's Remark 1 conjectures that the same extremal value holds at all lengths. The calculation below gives two exceptions and completes the smaller lengths. It uses the period-17 construction, Axenovich and Martin's solitary-color lemmas, and the three-color density theorem of Axenovich and Fon-Der-Flaass. [Alon–Caro–Tuza](https://www.cs.tau.ac.il/~nogaa/PDFS/Publications/Sub-Ramsey%20numbers%20for%20arithmetic%20progressions.pdf) [Axenovich–Martin](https://arxiv.org/abs/1605.06570v2) [Conlon–Jungić–Radoičić](https://math.colgate.edu/~integers/a12int2005/a12int2005.pdf) [Axenovich–Fon-Der-Flaass](https://doi.org/10.37236/1754)

## Extremal color class size and three colors

Write $f(n)$ for the smallest possible largest color class of a coloring of $[n]$ with no rainbow 3-AP. Let $Q(n)$ be the largest-class size minimized over all length-$n$ windows of the period-17 pattern
$$
G:\{0\},\qquad R:\{\pm1,\pm2,\pm4,\pm8\},\qquad B:\{\pm3,\pm5,\pm6,\pm7\}
$$
on residues mod 17. This pattern has no rainbow 3-AP. A progression with a $G$ entry either has a second $G$, or its two other entries are related by doubling or negation in the residue classes. Both operations preserve their colors. We prove
$$
f(n)=Q(n)-\mathbf1_{\{8,16\}}(n).
$$
For $n=8$ the coloring `01121220` has maximum class size 3, and for $n=16$ the coloring `0100202220020221` has maximum class size 7. The checker verifies their progressions directly.

In lower-bound tests with $n\ge23$, suppose a rainbow-free coloring has cap $k=Q(n)-1$. Put $T=\lfloor(n+4)/6\rfloor$. We use $n>5T$, $k\ge2T$, $n-2k\ge3$, and $\lfloor n/2\rfloor>k$. The arithmetic in the checker proves these for all relevant $n$. Any rainbow-free coloring can be merged to one with exactly three nonempty colors of cap $k$, as follows.

- With two colors larger than $T$, their complement is at most $T$. Otherwise merging all remaining colors would violate the three-color density theorem. The complement is nonempty since $n>2k$.
- With exactly one color larger than $T$, denote the total size of all smaller colors by $W$. If $W>3T$, accumulate small colors until the first total greater than $T$. It is at most $2T$, and its complement among the small colors is greater than $T$, again a contradiction. Thus $W\le3T$. Also $W>k$. Accumulate small classes to a first total at least $W-k$. The total is at most $W-k+T-1\le4T-k-1\le k$ and the remainder is at most $k$. Both groups are nonempty.
- With every class at most $T$, two successive first totals greater than $T$ are at most $2T$ each, leaving a third group larger than $T$ by $n>5T$. This contradicts the density theorem.

Merging cannot introduce a rainbow progression. By Axenovich–Martin Lemmas 4 and 5, one color $G$ never occurs twice consecutively. Its neighbors have a single color $R$ because $G$ occurs at least $n-2k\ge3$ times. Name the third color $B$. There is an adjacent $BB$ pair. Otherwise all non-red positions are isolated, contrary to the cap on red and $\lfloor n/2\rfloor>k$.

## The positions of the green color

Every two greens have distance at least four, and positions at distance one or two from a green are red. Here are direct arguments for these claims, which also give the geometric constraints used by the enumeration.

If there are greens distance two apart, take a first $BB$ pair on one side of them, reversing the interval if needed. The pair cannot be between the greens, since their neighbors are red. The entry of the pair of matching parity has consecutive midpoints with the two greens. Each midpoint is blue or green to avoid a rainbow and a consecutive pair in these colors must be blue. This is an earlier $BB$, or consists of positions between the two greens, where blue is excluded. Thus greens have distance at least three. A blue at distance two from a green would now give a rainbow consecutive 3-AP through the intervening red. In particular any pair of positions at distance one or two both belonging to $\{B,G\}$ consists of blues.

For greens at $u$ and $u+3$ again take a first later $BB$ at $b,b+1$ after reversing if necessary. If $b-u$ is odd, halving the gaps from the greens to $b+1,b$ respectively gives consecutive blues strictly before $b$. If $b-u$ is even, use $b,b+1$ respectively to get blue midpoints $t,t+2$. These are blue by the distance-two observation. Since $t>u$, either $t$ is beyond $u+3$ or it contradicts the known colors of $GRRG$. One of $u,u+3$ has the parity of $t$. Taking both midpoints with that same green gives an earlier $BB$. In both parity cases any forced blue at or before $u+3$ lies in the indicated green or red positions. This excludes the gap three.

For consecutive greens at $x,y$, let their gap length be $d=y-x$. Label the internal positions by residues $1,\dots,d-1$. Their colors are red or blue. The $3$-AP with endpoint $x$ or $y$ implies equality of the colors at $i$ and $2i\bmod d$ when the latter is nonzero. Residues $1,2,d-2,d-1$ are red. The checker computes the connected components of these equality constraints for $4\le d\le20$. The only gaps containing $BB$ in this range are $15$ and $17$, each with a unique pattern. Their red residues are respectively $\{\pm1,\pm2,\pm4,\pm7\}$ and $\{\pm1,\pm2,\pm4,\pm8\}$.

Either short gap containing $BB$ determines every nonzero residue relative to its left endpoint throughout $[n]$. To see this, translate the endpoints to $0,d$. For any residue $r\ne0$, an entry at position $t>d$ with this residue cannot be green. For each $r$ the checker verifies a predecessor of blue at distance one or two, or a pair of predecessors at distances $u,2u$ for $1\le u\le\lfloor d/2\rfloor$ whose prescribed colors are red and blue. In the first case use the distance-one/two exclusion and in the second use the 3-AP ending at $t$. These predecessors are after position $0$ and have already been determined by induction. Using the endpoint $0$ or $d$ of matching parity with $t$, the midpoint is an already-determined nonzero residue. Its color agrees with the prescribed color at $t$ by doubling invariance, so the progression forces equality. Reflection gives the same induction to the left because both residue patterns are symmetric under negation.

The gap 17 is incompatible with the cap $k<Q(n)$. Even allowing arbitrary colors at residues $0$ cannot decrease either the red or blue count of the prescribed period-17 window. The gap 15 is also excluded, because the minimum red count over all period-15 phases exceeds $k$. That comparison is checked in the arithmetic part. Hence every green-to-green gap containing $BB$ has length at least 21.

## Bounds for the remaining configurations

Let $g$ be the total number of greens. Let $b,b+1$ be the first pair of adjacent blues. There are two cases, allowing reflection of the whole interval.

### At least three greens before the first pair of blues

Let $p\ge3$ be the number of greens before $b$, and $\ell$ their last position. Choose greens $x<x'$ before $b$ of the same parity, with $x'$ as large as possible. At least one of the last two greens repeats an earlier parity because there are only two parities and $p\ge3$. Consequently $x'\ge4p-7$.

One has $n<2b+2-x'$. Otherwise the 3-APs from $x'$ through $b,b+1$ force both entries at $2b-x',2b+2-x'$ to be blue or green. They are both blue by the distance-two observation. Their midpoints with $x$ give an adjacent blue pair starting at $b-(x'-x)/2$, contradicting firstness. This proves $2b\ge n+x'-1$. In particular $2b>n$ since $x'\ge5$.

There are at most two greens after $b+1$. Otherwise choose two of the same parity, $y<y'$. The 3-APs with endpoint $y'$ and centers $b,b+1$ force blues at $2b-y',2b+2-y'$. They lie in the interval since $2b>n\ge y'$, and again use the distance-two observation. Taking midpoints with $y$ gives adjacent blues earlier than $b$, a contradiction.

There is no $BBBB$ after $b+1$, since from any such four entries one can take two distance two apart of the parity of $x'$. Their midpoints with $x'$ are adjacent blues strictly before $b$, using $n<2b+2-x'$ and the fact that the first of the two entries is at most $n-2$.

Finally, $b\ge2\ell-2$. If $b<2\ell-2$, reflecting $b,b+1$ across the green $\ell$ would force adjacent blues inside $[1,b-1]$. The positions of the red entries in $[1,\ell]$ reflect to red entries in $[\ell+1,2\ell-1]$. This mirror interval lies before or ends at $b+1$, has no green by the definition of $\ell$, and each reflection gives a 3-AP centered at $\ell$. If the mirror were to hit either blue at $b,b+1$, the stated equality of colors would rule out that red entry.

We now count reds. In $[1,\ell]$ the initial non-green segment has at least half its positions red since it ends with red and has no $BB$. Each full green-to-green gap of length $d$ counted with its left green has at least $d/2+1$ reds. Its internal positions start and end with two reds, and other blue positions are isolated. The bound also holds directly for $d=4$. Thus the red count of $[1,\ell]$ is at least $(\ell-1)/2+p-1$. The mirror interval contains at least the same number. The remainder of $[\ell+1,b+1]$ has length $b+2-2\ell$, and at least half its length minus one is red because there is at most the final adjacent pair of blues and no greens. After $b+1$ there are no four consecutive non-reds: each green is surrounded by red on available sides, and there is no $BBBB$. This tail contributes at least $(n-b-4)/4$ reds. Summing gives
$$
|R|\ge(n+b)/4+2p-4.
$$
Together with $2b\ge n+4p-8$, this implies $|R|\ge 3n/8+(5/2)p-5$. Since $p\ge g-2\ge n-2k-2$ and $|R|\le k$, the cap is impossible if $48k<23n-80$.

### At most two greens on each outer side of the blue pairs

Only the first and last green-to-green gaps may lack $BB$. Indeed, a gap entirely before the first $BB$ or entirely after the last $BB$ must be an outer gap by the bound of two greens. Otherwise, if it lacks $BB$, there are blue pairs on both sides. Take the nearest such left pair at $w,w+1$ and right pair at $z-1,z$ for a gap with endpoints $x<y$. Reflect if needed to arrange $x-w\le z-y$. Reflecting $w,w+1$ across the green $x$ gives adjacent blues at $2x-w-1,2x-w$. They lie inside the interval and strictly before $z$. They cannot straddle the green $y$. If they lie left of $y$, they give a $BB$ in the gap. If they lie right of $y$, they contradict the choice of the nearest right pair. This is the argument of Axenovich–Martin Lemma 7.

Each outer gap is at least four, and all $g-3$ intervening gaps are at least 21, giving $n\ge21g-54$. As $g\ge n-2k$, the cap is excluded when $21(n-2k)-54>n$.

## Exact finite checks and the infinite range

In the two cases above, the margins $23n-80-48k$ and $21(n-2k)-54-n$ respectively suffice when positive. The checker verifies both for the 510 consecutive lengths $159,\ldots,668$, together with the three-color reduction assumptions and the period-15 bound. That extends to all greater $n$ because adding 510 increases $k$ by 240, the period-15 red minimum by 272, and $T$ by 85. The two margins increase by 210 and 120 respectively. Likewise $n-5T$, $k-2T$, $n-2k$, $\lfloor n/2\rfloor-k$ and the minimum period-15 red count minus $k$ all increase. The periodic increments follow by adding complete periods. Thus the arithmetic check certifies the unbounded range.

For $1\le n\le22$, `small.cpp` recursively enumerates all partitions into color classes up to renaming. It adds an old color or the first new color, never exceeding the cap, and verifies all new progressions whose right endpoint was just assigned. This enumerates every possible rainbow-free coloring under the tested cap. At $n=8,16$ it tests one less than the exceptional value.

For $23\le n<159$, monotonicity of $f(n)$ allows checking only lengths where the proposed value rises. The arithmetic inequalities eliminate some of these. On all remaining lengths, `green_patterns.cpp` enumerates possible green sets in both configurations.

- In the second case it begins with $g\ge n-2k$, places the greens in increasing order, and allows the first and last gaps to be at least four and the others at least 21.
- In the first case it tests each prefix size $p\ge\max(3,n-2k-2)$ with $20p\le8k-3n+40$ by the earlier inequality for $|R|$. From $|R|\ge(n+b)/4+2p-4$ we get $b\le4k-n-8p+16$. It places the prefix greens with minimum gap four and last position at most half this bound plus one. For each prefix it calculates the actual largest $x'$ of a repeated parity, so $b$ must be at least $\max(2\ell-2,\lceil(n+x'-1)/2\rceil)$. Zero to two further greens can occur, each strictly after the blue pair and respecting gap four. Allowing every tail after the smallest possible such $b$ includes all actual green sets. Counting some sets that would fail other constraints is safe for the exclusion.

For a fixed green set, every progression with exactly one green forces equality of the red/blue choices on its other two points. There are no further rainbow constraints: zero, two or three greens in a progression already prevent three distinct colors. Union-find computes these equality components, forcing red at distances one and two from greens. A bitset subset-sum of the remaining component sizes then determines whether the red cardinality can be between $n-g-k$ and $k$. This criterion exactly tests whether a red/blue extension with the cap exists for that green set.

Run `python verify.py` with a C++20 compiler. It checks the exceptional upper witnesses, the small residue patterns and tail arithmetic, builds and runs the two finite enumerators, and checks their answer on every residual size. All calculations use integers. The proof of the geometric reductions is given above, so the check exhausts the remaining finite cases.

Finally, for $a\ge1$, $Q(17a+t)-8a$ for $0\le t\le17$ has the values
$$
0,0,1,2,2,3,3,3,4,4,5,5,6,6,7,7,8,8.
$$
A full period contributes eight reds, eight blues and one green, and the largest color class of a nonempty window of length at least 17 is red or blue. The same offset table holds on $1\le t\le17$ for $a=0$ with $Q(1)=1$. The least $n$ with $f(n)>k$ gives the formula and the two exceptions at the beginning.

## Lean verification scope

`Threshold.lean` proves `upper_cap` at every positive length, including the two exceptional words. It checks the period-17 progressions on all pairs of residues, lifts the check to all starting points and step sizes, and proves the cap from exact window counts. It also checks the lower red count for every period-15 phase, the lower red-or-blue count for every period-17 phase, and the displayed predecessor condition for both short periods.

`density_and_margins_forever` proves both exclusion margins and all accompanying density inequalities at every length at least 159. `global_lower` checks coverage of the 49 residual lengths and uses restriction to smaller intervals where the proposed cap stays level. `exact_threshold` proves the displayed all-k least length from that reduction, using the directly verified upper colorings and adjacent cap inequalities.

The Lean theorem takes three inputs. The `small` and `residual` inputs are the exclusions checked by `small.cpp` and `green_patterns.cpp`. The `geometry` input is the written near-green and color-counting argument, which uses the published three-color density theorem and solitary-color lemmas cited above. Lean checks the arithmetic and the passage from these inputs to the all-k result. Use `python verify.py` for the exhaustive tests and `python tools/lean_check.py --require-compile <path-to-Threshold.lean>` from the repository root for the Lean proof.
