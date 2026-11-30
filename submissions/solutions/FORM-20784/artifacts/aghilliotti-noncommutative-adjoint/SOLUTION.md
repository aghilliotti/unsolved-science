# The incline adjoint identity characterizes commutativity

## The question in the catalog source

Zhou Meiping (周梅萍) and Tan Yijia (谭宜家), *An open problem on incline matrices*, Journal of Fuzhou University (Natural Science) **34** (2006), 313–315, ask the following on p. 313.

> 坡 R 上的 n 阶矩阵 A = (aᵢⱼ) 若满足条件 ∀ i, j, k ∈ {1, 2, ⋯, n}，均有 aᵢᵢ ≥ aⱼₖ，问是否有 Aⁿ⁻¹ = adj(A)？

Translation. For an $n$-by-$n$ matrix $A=(a_{ij})$ over an incline $R$, if $a_{ii}\ge a_{jk}$ for all $i,j,k\in\{1,\ldots,n\}$, must $A^{n-1}=\operatorname{adj}(A)$?

The next sentence states the paper's conclusion with the extra hypothesis that $R$ is commutative, using the phrase “在 R 是交换坡的情况下.” Theorem 1 on p. 315 establishes that conclusion. On p. 314 the authors introduce a commutative default for their technical development. [Publisher abstract and full text](https://xbzrb1.fzu.edu.cn/ch/reader/view_abstract.aspx?file_no=20060377&flag=1)

The question is attributed to Jun-Sheng Duan, *The transitive closure, convergence of powers and adjoint of generalized fuzzy matrices*, Fuzzy Sets and Systems **145** (2004), 301–311. Duan's Definitions 3 and 4 on pp. 305–306 define the permanent as a sum over permutations with factors in increasing row order, and $(\operatorname{adj}(A))_{ij}$ as the permanent of the submatrix obtained by deleting row $j$ and column $i$. His p. 309 statement says “Over an incline” but follows a paragraph on p. 306 establishing a commutative scope for the following material. We address the explicit unrestricted question in the 2006 catalog source, independently of how the scope of Duan's original wording is read. [Duan's article](https://doi.org/10.1016/S0165-0114(03)00165-9)

## A counterexample of order three

Use ordinary incline matrix multiplication, namely the sum of ordered products $a_{ik}b_{kj}$. Let $R$ consist of these four maps on the chain $0<1<2$, written as triples of values in domain order.

| Element | Values |
| --- | --- |
| $0$ | $(0,0,0)$ |
| $a$ | $(0,0,1)$ |
| $b$ | $(0,1,1)$ |
| $1$ | $(0,1,2)$ |

Addition is pointwise maximum and multiplication is composition $fg=f\circ g$, so $g$ acts first. The maps form a chain $0<a<b<1$ pointwise and are closed under composition. The multiplication table is

| $\cdot$ | $0$ | $a$ | $b$ | $1$ |
| --- | --- | --- | --- | --- |
| $0$ | $0$ | $0$ | $0$ | $0$ |
| $a$ | $0$ | $0$ | $0$ | $a$ |
| $b$ | $0$ | $a$ | $b$ | $b$ |
| $1$ | $0$ | $a$ | $b$ | $1$ |

Each map is monotone and pointwise at most the identity. Thus $f(g(x))\le f(x)$ by monotonicity and $f(g(x))\le g(x)$ because $f\le 1$. Composition distributes on both sides over the pointwise maximum, since monotone self-maps of a chain preserve binary maxima and pointwise maximum distributes through precomposition. The constant zero is absorbing since each map fixes $0$, and the identity is the top element and a multiplicative unit. These observations verify that $R$ is an incline, with $ab=0$ and $ba=a\ne 0$.

Let
$$
A=\begin{pmatrix}
1&0&0\\
b&1&0\\
0&a&1
\end{pmatrix}.
$$
Every diagonal is the top element. The $(3,1)$ entry of $A^2$ is $0\cdot1+ab+1\cdot0=0$. The corresponding adjoint entry deletes row $1$ and column $3$. The remaining matrix in induced row and column order is
$$
\begin{pmatrix} b&1\\0&a\end{pmatrix}.
$$
Its permanent is $ba+1\cdot0=a$. Hence $A^2\ne\operatorname{adj}(A)$ under exactly the stated dominance condition. Order three is the smallest possible dimension. For order two the adjoint preserves the off-diagonal entries and interchanges the diagonal entries, which are equal under the dominance condition. Four elements is the smallest possible carrier for a noncommutative incline with distinct absorbing zero and identity, since any smaller carrier has at most one other element.

## Exact boundary for each dimension

Fix any $n\ge3$ and a unital incline $R$ with absorbing zero as in Duan's convention. The identity $A^{n-1}=\operatorname{adj}(A)$ for every matrix satisfying the dominance condition holds if and only if the multiplication of $R$ is commutative.

Sufficiency is Zhou–Tan's Theorem 1. For necessity, let $a,b$ be arbitrary elements of $R$ and use the displayed matrix on the first three indices, with the remaining indices isolated and diagonal entries $1$. All entries are at most $1$. Every walk of length $n-1$ from $3$ to $1$ that uses positions other than the zero-filled ones has the two off-diagonal steps $3\to2\to1$ in that order, with the remaining steps diagonal. Such a walk exists, and all these terms are $ab$. Additive idempotence gives $(A^{n-1})_{31}=ab$, including when one of $a,b$ is zero.

In the minor with row $1$ and column $3$ removed, rows $4,\ldots,n$ must choose their own columns to avoid the zero-filled positions. Among rows $2,3$ and columns $1,2$, only the assignment $2\to1$, $3\to2$ avoids the zero-filled positions. It contributes $ba$ in increasing row order. Therefore the universal equality forces $ab=ba$. This works for every fixed $n\ge3$.

The later generalization by Jiang and Tian, *The composition, convergence and transitivity of powers and adjoint of generalized fuzzy matrices* (2016), Theorem 4.3, proves the same identity for their commutative path algebras. Its §6 asks whether the paper's conclusions extend to noncommutative path algebras. This example also belongs to that class of path algebras once their commutativity assumption is dropped, and settles the extension of that specific theorem. [Jiang–Tian, pp. 393 and 396](https://ijpam.uniud.it/online_issue/201636/34-JiangTian.pdf)

## Exact verification

Run `lean Proof.lean` using Lean 4.36.0. The kernel checks the four-element semiring tables for all inputs and verifies the dominance, matrix square entry, permanent-minor entry and strict discrepancy. Each main theorem uses only propositional extensionality. The arbitrary-order equivalence above is a written deduction from the two-step path calculation and the published commutative theorem.

Run `python3 verify.py` for an independent implementation using explicit maps and iterated semiring matrix multiplication and permanent evaluation. It also checks padded instances through order eight.
