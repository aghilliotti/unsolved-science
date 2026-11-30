# The quorum coloring number of complete multipartite graphs

Sahbi’s §6 Open Problem 3 asks for complete multipartite graphs of quorum coloring number one beyond the odd number of three-vertex parts in Corollary 4.2. The following formula gives the quorum coloring number for every complete multipartite graph, including a classification of all graphs requested in the problem. The four earlier questions answered in the article and the separate §6 diameter-two question are outside this claim. [Sahbi (2021), §6 Open Problem 3](https://www.numdam.org/item/10.1051/ro/2021116.pdf)

Let \(G=K_{n_1,\ldots,n_k}\) with positive part sizes, let \(N=\sum_i n_i\), and let \(o\) be the number of odd part sizes. A quorum coloring is a partition into nonempty color classes such that every vertex sees its own color on at least half of its closed neighborhood. Let \(\psi_q(G)\) be the maximum number of classes. Then

| Case | \(\psi_q(G)\) |
|---|---:|
| \(k=1\) | \(N\) |
| \(k\ge2\) and some part has size \(N-1\) | \(1+\lfloor N/2\rfloor\) |
| \(G=K_{3,3}\) | \(3\) |
| \(N\) odd and \(o\ge3\) | \(1\) |
| All other cases | \(2\) |

In particular, for \(N\ge2\) the number is one exactly when **\(N\) is odd and at least three parts have odd size**. For even \(N\), four or more odd parts still allow a two-color quorum coloring. The one-vertex graph has number one. Examples beyond Corollary 4.2 include \(K_{5,5,5}\) and \(K_{5,5,5,2r}\) for every \(r\ge1\).

## Deciding whether two colors are possible

If there is a quorum coloring with at least two colors, merging colors into two nonempty classes preserves the inequalities. It therefore suffices to decide existence of a two-color quorum coloring.

Write the two classes as \(A,B\), with \(|A|\le |B|\), and set \(d=|B|-|A|\). In part \(i\), let \(a_i,b_i\) count its vertices in each class and set \(\delta_i=b_i-a_i\). Then \(\sum_i\delta_i=d\) and \(\delta_i\equiv n_i\pmod2\). For every vertex in part \(i\), the excess of color \(B\) over color \(A\) in the open neighborhood is \(d-\delta_i\). Since an \(A\) vertex adds one to its own color in the closed neighborhood, each part containing an \(A\) vertex must satisfy

\[
\delta_i\ge d-1. \tag{1}
\]

Similarly, a part containing a \(B\) vertex must satisfy \(\delta_i\le d+1\).

If \(N\) is odd then \(d\) is a positive odd integer, so every \(\delta_i\) is nonnegative. This follows from (1) when the part contains an \(A\) vertex and from \(\delta_i=n_i\) otherwise. In particular each odd part contributes at least one. Choose a part \(j\) containing an \(A\) vertex. If \(n_j\) is odd, (1) and parity give \(\delta_j\ge d\). With three or more odd parts, the remaining odd parts contribute at least two, contradicting \(\sum_i\delta_i=d\). If \(n_j\) is even, (1) gives \(\delta_j\ge d-1\), and three other odd parts contribute at least three. This also contradicts the sum. Thus no nontrivial quorum coloring exists in this case.

For even \(N\ge2\), split every even part equally. In half of the odd parts give one extra vertex to \(A\), and in the other half give one extra vertex to \(B\). The number of odd parts is even and the resulting classes both have size \(N/2\). In each part \(|d-\delta_i|\le1\), which implies the local inequalities for both colors. For odd \(N\ge3\) with exactly one odd part, split every even part equally and give \(B\) one extra vertex in the odd part. Then \(d=1\) and again \(|d-\delta_i|\le1\) in each part, with both classes nonempty. These cases exhaust \(o\le1\) for odd \(N\) and all even orders.

## Deciding whether three or more colors are possible

For a one-part graph, all vertices may receive distinct colors. If a part has size \(N-1\) and there are at least two parts, the graph is a star. The center's color must occur on at least \(\lfloor(N-1)/2\rfloor\) leaves as well, and the other leaves may all receive distinct colors. This gives \(1+\lfloor N/2\rfloor\) colors. These cases include the two-vertex complete graph.

All remaining graphs have minimum degree at least two. Suppose one has a quorum coloring with at least three classes, and let \(C\) be a smallest class of size \(c\le N/3\). At a vertex of degree \(d_v\) the quorum condition requires at least \(\lfloor d_v/2\rfloor\) same-colored neighbors. Since the minimum degree is at least two, every color class contains at least two vertices and \(N\ge6\). Also \(C\) must meet at least two parts, as one part is independent.

If \(C\) meets part \(i\), then at most \(c-1\) vertices of \(C\) are neighbors of any vertex there. Thus

\[
c-1\ge\left\lfloor\frac{N-n_i}{2}\right\rfloor
\quad\Longrightarrow\quad n_i\ge N-2c+1>N/3.
\]

There can be at most two such parts. Write them as \(i,j\). The vertices of \(C\) in each of those parts see neighbors of color \(C\) only in the other part. Adding the lower requirements on those two counts yields

\[
c\ge\left\lfloor\frac{N-n_i}{2}\right\rfloor+\left\lfloor\frac{N-n_j}{2}\right\rfloor
\ge\frac{2N-n_i-n_j-2}{2}\ge \frac{N-2}{2}.
\]

Together with \(c\le N/3\), this gives \(N\le6\). Thus \(N=6\) and all inequalities in this chain are equalities. In particular \(n_i+n_j=N\), and both \(N-n_i\) and \(N-n_j\) are odd. The minimum degree condition makes both at least three, so \(n_i=n_j=3\). Conversely, three colors work on \(K_{3,3}\) by assigning one vertex from each part to each class. No color class can be a singleton there, so three is optimal. Together with the two-color classification this proves the formula.

## Earlier results and exact check

Hedetniemi, Hedetniemi, Laskar and Mulder already gave the star and complete bipartite values, including the exceptional \(K_{3,3}\), in their original quorum-coloring work. Sahbi treats the special family of odd numbers of 3-parts. The earlier locally balanced partition result of Gharibyan and Petrosyan, Theorem 1, finds exactly the parity restriction above for **open-neighborhood balance**, which requires \(|d-\delta_i|\le1\) in every part even if one color is absent from it. That stronger existence condition gives the positive constructions. Its nonexistence result alone does not exclude a quorum coloring, which only imposes each color’s inequality where that color appears. The argument using (1) rules out all quorum colorings with two or more colors in the remaining parity case, and the smallest-class argument gives the general upper bound for more colors. [Hedetniemi et al., working paper, Propositions 16–17](https://repub.eur.nl/pub/37620/EI2012-20.pdf) [Sahbi, Corollary 4.2](https://www.numdam.org/item/10.1051/ro/2021116.pdf) [Gharibyan and Petrosyan, Theorem 1](https://mpcs.sci.am/index.php/mpcs/article/download/68/46)

Run `python verify.py` for an exhaustive check of all 96 complete multipartite shapes through order nine. The checker enumerates set partitions independently of the proof and tests the original closed-neighborhood inequality on every vertex of each candidate coloring that can beat the incumbent.
