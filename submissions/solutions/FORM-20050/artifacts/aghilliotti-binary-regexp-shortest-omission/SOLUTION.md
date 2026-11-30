# Binary regular expressions with longer shortest excluded words

For every integer $k\ge1$, there is an ordinary binary regular expression of alphabetic width $12k+64$ whose shortest excluded word is unique and has length

$$
(3k+4)2^{k-1}+2.
$$

For the function $h(n)$ in Ellul, Krawetz, Shallit and Wang’s Open Problem 6, this gives $\liminf_{n\to\infty}\log_2 h(n)/n\ge1/12$. Their Theorem 33 gives the lower exponent $1/75$. Martynova and Okhotin’s published DFA bound gives an upper exponent $1/2$ for the same $h(n)$. The result improves the explicit lower exponent. [Ellul–Krawetz–Shallit–Wang, §5, Open Problem 6](https://cs.uwaterloo.ca/~shallit/Papers/re3.pdf#page=28) · [Martynova–Okhotin, Corollary 1](https://arxiv.org/abs/2504.20555).

## Expression

Alphabetic width counts literal occurrences of $0$ and $1$ in the expression tree. Juxtaposition, $+$ and star denote concatenation, union and Kleene star. An exponent $k$ denotes $k$ concatenated copies. Every use of a named expression below is expanded as a fresh copy.

Use the binary prefix code $A=0$ for digit zero, $B=10$ for digit one and $D=11$ for the delimiter. Write the digit and token expressions as

$$
C=(\varepsilon+1)0, \qquad U=0+1(0+1).
$$

The words in $L(C)$ are exactly $A,B$, while $L(U)$ contains exactly $A,B,D$. Every binary word parses uniquely as a sequence of these tokens, optionally followed by a final unpaired literal $1$. Consequently $U^*1$ detects precisely the words with an incomplete final token.

Define

$$
J_k = (\varepsilon+C)^{k-1}D + C^{k+1}
 + ( B^*B + C^*AC^*A ) U^k B
 + ( B^*A + C^*AC^*B ) U^k A.
$$

The regular expression is

$$
E_k=\varepsilon + D + U^*1 + (C+DA^*B) U^*
       + U^*(C+AB^*D) + U^* D J_k U^* .
$$

The four terms of $J_k$ have widths $2k$, $2k+2$, $4k+12$, and $4k+11$. The last top-level term has width $12k+35$. The other top-level terms have widths $0,2,5,11,11$, giving $12k+64$ in total.

## Exact language of the complement

Work first with a complete sequence of tokens. The terms $\varepsilon+D$ exclude the sequences with no tokens or just one delimiter from the complement. The initial and final $C$ alternatives in $E_k$ require the sequence to start and end with delimiters. In $J_k$, the first term detects fewer than $k$ digits between delimiter tokens, and the second detects more than $k$ digits immediately following a delimiter. Thus a word outside $L(E_k)$ has at least one block of exactly $k$ digit tokens, with delimiters at both endpoints and between each pair of successive blocks. All these detections are token-aligned because the code is prefix-free.

The term $DA^*BU^*$ detects a digit one in the first block, by choosing its first occurrence. Likewise $U^*AB^*D$ detects a digit zero in the last block, by choosing its last occurrence. Interpret digits in each block in least-significant-first order. The complement then starts with value zero and ends with value $2^k-1$.

For consecutive blocks $x,y$, adding one modulo $2^k$ flips the digit of $x$ at position $i$ exactly when every earlier digit in that block is one. In a formatted word, the tokens strictly between $x_i$ and $y_i$ number exactly $k$. They consist of the remaining $k-i-1$ digits of $x$, a delimiter and the first $i$ digits of $y$. The third term of $J_k$ detects an actual $B$ in the next block where $A$ is required. Its $B^*B$ alternative requires a carry and a source digit $B$. Its $C^*AC^*A$ alternative requires an earlier $A$, so there is no carry, and a source digit $A$. An analogous check using the fourth term detects an actual $A$ where $B$ is required. The initial delimiter $D$ before $J_k$ pins the start of the source block. No final-block source digit can pass either test, since too few tokens remain for both the gap and target digit.

It follows in both directions that the complement consists exactly of correctly formatted modular successor sequences starting at zero and ending at $2^k-1$. The shortest such sequence has the $2^k$ blocks for values $0,1,\ldots,2^k-1$ in order. The others repeat this cycle a positive number of additional times and have strictly greater binary length. Half the digits in the shortest sequence are zero and half are one, because at each position exactly $2^{k-1}$ of the $2^k$ values have a one. Each zero costs one bit and each one costs two bits. There are $2^k+1$ delimiters of length two. The total length is therefore

$$
3k2^{k-1}+2(2^k+1)=(3k+4)2^{k-1}+2.
$$

## Bounds for all widths

Given $n\ge76$, let $k=\lfloor(n-64)/12\rfloor$. This is at least one. If necessary, union $E_k$ with repeated copies of the literal $0$ until its width is exactly $n$. The word $0$ already belongs to $L(E_k)$, so this adds one unit of width per copy without changing the shortest exclusion. Hence

$$
h(n)\ge (3k+4)2^{k-1}+2.
$$

In particular $h(n)>2^{n/12}$ for all sufficiently large $n$. The source’s asymptotic form $h(n)=2^{\Theta(n)}$ stays the same. The improvement is in the explicit exponent.

For the upper bound, Martynova and Okhotin’s Corollary 1 constructs an equivalent DFA on at most $2^{n/2+(\frac{\log_2 e}{2\sqrt2}+o(1))\sqrt{n\ln n}}$ states. If there is an excluded word, a shortest path in this DFA to a rejecting state cannot repeat any state, giving an upper bound of one less than the number of states. This upper bound is cited here for the two-sided bounds requested in the source. [Martynova–Okhotin, Corollary 1](https://arxiv.org/html/2504.20555v1#S4).

## Relation to earlier results and reproduction

The source’s construction also uses a binary counter. It stores a copy of the predecessor and successor digits in each intermediate token, checks the overlap, then encodes five symbols using three bits each. The construction above checks a successor digit directly across adjacent blocks and uses three prefix-coded tokens. It also factors the fixed gap so that there is one width contribution per expected target digit. Results for arbitrary NFAs with long shortest omitted words measure the number of states. That measure alone gives no regular expression of comparable alphabetic width. [Ellul–Krawetz–Shallit–Wang, Theorems 32–33](https://cs.uwaterloo.ca/~shallit/Papers/re3.pdf#page=28) · [Krötzsch–Masopust–Thomazo, §4](https://arxiv.org/abs/1609.03460) · [Balun–Masopust–Osička, §4](https://doi.org/10.1016/j.tcs.2026.116259).

The journal lists a 2004 version and a corrected 2005 edition. The result here follows the authors’ full text in the 2005 edition. The existing FORM-20050 spec audit identifies multiple questions in this paper and proposes a benchmark around descriptional conversion. Open Problem 6 concerns the omitted-word length. [Journal’s correction notice](https://jalc.de/issues/2005/issue_10_4/abs-407.pdf) · [Upstream #1060](https://github.com/Okidoki9903/unsolved-science/pull/1060).

Run `python3 verify.py` for the exact finite checks. The script expands the expression tree, counts its literals, constructs a Thompson epsilon-NFA, and performs breadth-first search over determinized subsets. The first rejecting subset produces a shortest excluded word. The script compares that word against the entire encoded counting sequence. The all-$k$ proof above handles widths beyond the finite test range.
