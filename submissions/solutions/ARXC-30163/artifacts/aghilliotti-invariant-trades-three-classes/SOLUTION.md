# Three-class games with any prescribed number of minimal winning types

Freixas, Freixas and Kurz's Conjecture 6.3 asks for every $r\ge5$ and $m\ge3$ for a complete simple game with exactly $r$ shift-minimal winning coalition types and shortest invariant trade of length $m+1$. The construction below proves the conjecture with exactly three voter classes, also giving the corresponding entry for three classes in the source's Table 3. [arXiv:1603.00329v2, §6, PDF p. 19](https://arxiv.org/pdf/1603.00329v2#page=19)

For type vectors $x$ and $y$, write $x\succeq y$ when each successive prefix sum of $x$ is at least the corresponding prefix sum of $y$. An invariant trade consists of equally long lists of shift-minimal winning types and losing types whose vector sums are equal. The source's §4.1 and Lemma 4.1 identify this formulation with trades of individual voters. In particular any individual trade induces one on types. We will give a direct individual realization of the attaining type trade.

## The game and its $r$ minimal winners

Set $S=r-1$ and $M=m+1$. Use ordered class sizes $(S+1,SM,M)$. For counts $x=(a,b,c)$ define $F(x)=Ma+b+c$ and $Q=M(S+1)$. Above quota the coalition wins, and below quota it loses. At equality a coalition wins exactly when $1\le a\le S$ and $b>M(S-a)$.

The shift-minimal winning types are the $S+1$ rows
$$
u=(S+1,0,1),\qquad
v_j=(j,M(S-j)+1,M-1)\quad(1\le j\le S).
$$
These are valid within the caps. The row $u$ scores $Q+1$ and the rows $v_j$ score $Q$.

To check that they generate the winning set under dominance, first note that
$$F(x)=(M-1)a+(a+b+c).$$
It is nondecreasing under prefix dominance. On a comparison at equal score, the first and total counts are unchanged. Thus any type dominating $u$ wins, and a type dominating $v_j$ wins either by strict score or by equality with $a=j$ and $b\ge M(S-j)+1$.

Conversely, $a=0$ forces $F(x)\le Q$ and the coalition loses. A winner with $a=S+1$ needs a positive tail and dominates $u$. If $1\le a\le S$ and $F(x)>Q$, then $b+c>M(S-a)+M$. The cap $c\le M$ gives $b\ge M(S-a)+1$. Both this type and a tying winner with the same $a$ therefore dominate $v_a$: the first counts agree, the second prefix is large enough, and the total is at least that of $v_a$.

The $v_j$ are incomparable because equal score forces equal first counts under dominance. No $v_j$ dominates $u$ by the first count. The total of every $v_j$ is at least $S+M>S+2$, the total of $u$, so $u$ dominates none of them. This proves the row count, gives monotonicity under replacement by a stronger voter, and makes the game complete. The rows actually distinguish all three classes. At $u$, replacing a strong voter by a middle voter lowers the first prefix and the coalition loses by minimality. At $v_S$, replacing a middle voter by a weak voter lowers the second prefix and again loses. Both replacements fit the caps. The empty coalition loses and the grand coalition wins.

## The exact trade obstruction

In any invariant trade, all types on the winning side score at least $Q$ and all losing types score at most $Q$. Since the number of entries and the sum of scores agree on both sides, every term has score $Q$. In particular no copy of $u$ occurs. Every winning row in a trade is thus a $v_j$ and has $b\equiv1\pmod M$.

A tying loser has $b=0$ when $a=S+1$. When $a=0$, the caps force $b=SM,c=M$. For $1\le a\le S$, equality and $c\le M$ give $b\ge M(S-a)$, while losing forces $b\le M(S-a)$. Thus in every case the losing middle count is divisible by $M$. Middle-count balance shows that the trade length is a multiple of $M$.

There is a trade of length $M$:
$$
M v_S = (S+1,0,0) + (M-2)(S,0,M) + (S-1,M,M).
$$
The losing types on the right all meet quota and are classified as losing. For a direct realization on individual voters, put $S-1$ common strong voters in every coalition, and use the two other strong voters as follows. The first appears in $M-1$ winning coalitions and the second in one. The loser of strong count $S+1$ uses both, the $M-2$ repeated losers use only the first, and the remaining loser uses neither. Number the $M$ participating middle voters and all $M$ weak voters from $1$ to $M$. Winning coalition $i$ contains middle voter $i$ and all weak voters except voter $i$. The repeated losers contain all weak voters, as does the remaining loser, which also contains all participating middle voters. The loser of strong count $S+1$ contains no middle or weak voters. The occurrence count of each individual voter agrees on both sides.

## Verification and antecedents

The Lean theorem `TradeThree.conjecture_six_three` checks the full type assertion for every $r\ge5$ and $m\ge3$: the number and actual minimality of the winning rows, strictness witnesses for the two adjacent classes, the universal lower bound on trade length and the attaining trade. The divisibility proof is also provided as `TradeThree.trade_multiple`. Run the repository's `tools/lean_check.py --require-compile` on `TradeThree.lean`.

With $S=1$ this family specializes to the source's two-row game in Lemma 6.1. Lemma 6.4 increases the number of voter classes while keeping the number of rows fixed. Here the number of voter classes is three for every $r$. Ordinary trade robustness, which also allows winning types that are not shift-minimal, is a separate question. Open repository [#520](https://github.com/Okidoki9903/unsolved-science/pull/520) concerns bounded-weight enumeration. [Journal version, DOI 10.1007/s11238-017-9606-z](https://doi.org/10.1007/s11238-017-9606-z)
