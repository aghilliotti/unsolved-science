# An indecomposable non-Noetherian semi-graded Artin–Schelter regular algebra

Lezama's §4.3 Problem 4 asks whether every semi-graded Artin–Schelter regular (SAS) algebra of finite Gelfand–Kirillov dimension is a left Noetherian domain. We construct an algebra over any field with left global dimension and Gelfand–Kirillov dimension both two that fails both conditions. The augmentation quotient and the top Ext group are one-dimensional. The only central idempotents are zero and one. [Original](https://arxiv.org/abs/1908.04880) [Journal version](https://doi.org/10.1007/s40304-021-00238-7)

## Construction

Fix a field $K$. Let $P$ be the path algebra of the graph with two vertices $b,c$, one arrow $y:b\to c$, and one loop $q$ at $c$. Use left-to-right concatenation. The stationary paths are $e_b,e_c$, and the positive-length paths are $q^j$ for $j\ge1$ and $yq^j$ for $j\ge0$.

Put $D=K[x,z]$ and let $M=(D/(x-1))\otimes_K P$ with its indicated $(D,P)$-bimodule structure. In particular, multiplication by $x$ on the left is the identity on $M$. Let
$$
B=\begin{pmatrix}D&M\\0&P\end{pmatrix}.
$$
Use the standard block matrix multiplication. Let $e$ be the identity of the $D$ corner in $B$. The augmentation $\varepsilon:B\to K$ is projection onto $D$ followed by $(x,z)\mapsto(0,0)$. The two corner identities $e$ and $1-e$ are nonzero orthogonal idempotents.

A central idempotent is block diagonal, because it commutes with $e$. The central idempotent in the $D$ component is either zero or one. In $P$, a central element has the form $a(q)+\lambda e_b$, with $a(q)\in K[q]$, because it commutes with $e_b$ and $e_c$. Commuting with $y$ forces $a(q)=\lambda e_c$. Thus the central idempotent in the $P$ component is also zero or one. Commuting with the nonzero upper-right block $M$ forces the two values to agree. This proves indecomposability as a ring.

## Semi-grading and growth

Use $B_0=K1_B$. For each positive degree, take the span of the following basis elements assigned that degree:

- A monomial $x^iz^j$ in $D$ of positive total degree has degree $i+j$.
- The stationary paths $e_b,e_c$ in $P$ have degree one. Its other paths have their ordinary lengths.
- In $M\simeq K[z]\otimes_K P$, give the tensor of $z^i$ and a path of length $j$ degree $i+j+1$, including stationary paths of length zero.

These spaces form a direct sum covering $B$. The missing constant of $D$ is $1_B-e_b-e_c$ and belongs to $B_0\oplus B_1$. Multiplication of paths respects the length upper bound, including the stationary paths that were assigned degree one. In the left action on $M$, evaluating $x=1$ can lower the degree. The right action on $M$ concatenates paths and also respects the upper bound. The remaining products either stay in $D$ or vanish. This proves the semi-grading rule $B_iB_j\subseteq \bigoplus_{k\le i+j} B_k$.

The degree-one generators are $x,z,e_b,e_c,q,y$ and the two module elements $1\otimes e_b,1\otimes e_c\in M$, so the semi-graded algebra is finitely generated and each homogeneous piece is finite-dimensional. The sum of all positive pieces is exactly $\ker\varepsilon$. Since it is already a semi-graded two-sided ideal, it equals the ideal $B_{\ge1}$ of Definition 1.15, and $B/B_{\ge1}=K$.

Let $F_n=\bigoplus_{i=0}^n B_i$. It equals the span of all words of length at most $n$ in the degree-one generators, because the displayed basis elements are produced by such words. For $n\ge1$, the contributions of $D,P,M$ to $\dim F_n$ are $\binom{n+2}{2}$, $2+2n$, and $2n+2\binom n2$ respectively. Consequently $\dim F_n=3\binom{n+2}{2}$, so $\operatorname{GKdim} B=2$.

## Left global dimension

The path algebra $P$ is hereditary. Here is a direct argument even with the loop. Let $S=K e_b\oplus K e_c$ and let $V$ be the $S$-bimodule spanned by $q,y$, so that $P=T_S(V)$. For any left $P$-module $N$ the sequence
$$
0\longrightarrow P\otimes_S V\otimes_S N
\xrightarrow{d} P\otimes_S N\longrightarrow N\longrightarrow0
$$
has $d(p\otimes v\otimes n)=pv\otimes n-p\otimes vn$ and final map $p\otimes n\mapsto pn$. Both induced modules are projective, because $S$ is a product of fields. The first term of $d$ identifies each length-$i$ component in its domain with the length-$(i+1)$ component of its codomain. The second term preserves length. Inspecting the highest nonzero component gives injectivity. In the cokernel, removing arrows one at a time gives $p\otimes n=1\otimes pn$, proving exactness.

Use the usual block description of left $B$-modules by $(L,N,f)$ with $L$ a left $D$-module, $N$ a left $P$-module and $f:M\otimes_P N\to L$ $D$-linear. The module $(L,0)$ has projective dimension at most two. Induction $L\mapsto Be\otimes_D L$ is exact, sends $D$-projectives to $B$-projectives, and $D=K[x,z]$ has global dimension two.

Induction from $P$ sends $N$ to $(M\otimes_P N,N,\mathrm{id})$ and is exact because $M$ is right $P$-projective. Indeed, $M$ is a direct sum of copies of $P$ as a right $P$-module. The displayed induced module therefore has projective dimension at most one by heredity of $P$. As a left $D$-module, $M\otimes_P N=(D/(x-1))\otimes_K N$ is a direct sum of copies of $D/(x-1)$, with projective dimension at most one. It follows that $(M\otimes_P N,0)$ has projective dimension at most one over $B$. The exact sequence
$$
0\longrightarrow (M\otimes_P N,0)
\longrightarrow (M\otimes_P N,N,\mathrm{id})
\longrightarrow (0,N)\longrightarrow0
$$
now gives projective dimension at most two for $(0,N)$. Each left $B$-module $(L,N,f)$ is an extension of $(0,N)$ by $(L,0)$, so $\operatorname{lgld}B\le2$.

## The augmentation Ext calculation

The augmentation module is induced from $D/(x,z)$ as $(D/(x,z),0)$. Inducing the two-variable Koszul resolution along $Be$ gives a projective resolution of this $B$-module. Applying $\operatorname{Hom}_B(-,B)$ yields the cochain Koszul complex on left multiplication by $x,z$ on $eB$. The projection $eB\to D$ is a right $B$-module map, with kernel $M$. Its Koszul kernel complex is contractible because $x$ acts on $M$ by the identity. For example, the cochain complex on $M$ has the consecutive maps $m\mapsto (m,zm)$ and $(a,b)\mapsto b-za$. The first is injective, its range is the kernel of the second, and the second is surjective.

Thus the cohomology is that of the Koszul complex on $D$. It vanishes outside degree two and is $D/(x,z)$ in degree two. The projection is right $B$-linear, so this identifies the top Ext with the right augmentation module $(B/B_{\ge1})_B$. Its nonvanishing also shows $\operatorname{lgld}B=2$. These are the homological requirements of Definition 4.3.

## Failure of Noetherianity

For $n\ge0$ the subspace $J_n=\operatorname{span}_K\{y,yq,\ldots,yq^n\}$ is a left ideal of $P$. The only basis path of $P$ ending at $b$ is $e_b$, so left multiplication scales each listed arrow path by the $e_b$ coefficient. The inclusions $J_n\subsetneq J_{n+1}$ are strict by linear independence of paths. The block projection $B\to P$ is surjective, and the inverse images give a strictly increasing chain of left ideals in $B$. Finally, $e(1-e)=0$ exhibits nonzero zero divisors.

## Machine check and proof scope

The Lean certificate models $D$ as the polynomial ring in $x$ over $K[z]$ and $M$ as $P[z]$. It embeds $B$ in $D\times \operatorname{Mat}_2(P[z])$, where the upper-left matrix coefficient records the evaluation of the separate $D$ coordinate at $x=1$. The reconstruction and block multiplication theorems identify this with the stated triangular algebra. The certificate proves the strictly increasing ideal chain in $P$, the surjection from $B$ to $P$, failure of left Noetherianity for $B$, the zero divisors, the central idempotent criterion, surjectivity of augmentation, and exactness of the entire displayed dual Koszul complex through the augmentation of its last term.

The written proof supplies the connected semi-grading and its word-growth count. It constructs the path-algebra resolution and the triangular induction argument for the global-dimension bound. It also identifies the verified cochain complex with the Ext complex using the standard two-variable Koszul projective resolution and the identification $\operatorname{Hom}_B(Be,B)=eB$. The given example therefore meets the printed SAS test with nonzero augmentation. In particular, the result applies even if one strengthens the definition by requiring the augmentation quotient to be nonzero. Remark 4.4 of the source also permits a zero augmentation quotient, and the source uses that case in positive-dimensional examples such as the Weyl algebra.

The scope above follows the author's arXiv v2 text. Lezama uploaded that same text to the journal article's public record in September 2021, after the journal issue appeared. Suárez, Reyes and Suárez apply Definition 4.3 to favorable subclasses of skew PBW extensions. This example concerns the full class allowed by the definition and does not impose the skew PBW hypotheses. [Author manuscript attached to the journal record](https://www.researchgate.net/publication/353762945_Some_Open_Problems_in_the_Context_of_Skew_PBW_Extensions_and_Semi-graded_Rings) [Homogenized skew PBW extensions](https://doi.org/10.1007/s40065-022-00410-z)
