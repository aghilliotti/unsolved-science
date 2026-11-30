# A closure theorem for inclusive varieties of semigroups

Problem 6.1 in *The Lyapin’s notebook* asks for Birkhoff-type operators characterizing inclusive varieties of semigroups. An identical inclusion \(u\mathrel{\widehat\in}V\) has one word \(u\) and a finite or countably infinite set of words \(V\). It holds in a semigroup \(S\) if \(h(u)\in h(V)\) for every evaluation homomorphism \(h:X^+\to S\). An inclusive variety is the class of all semigroups satisfying some set of identical inclusions. The question notes closure under subsemigroups and homomorphic images. The result below supplies a pair of algebraic closure operations, shows that neither follows from the other, and gives an operator formula for the generated inclusive variety. [Lyapin’s notebook, §6 and Problem 6.1](https://arxiv.org/html/2604.04763v1)

## The operations

All semigroups are nonempty. For a class \(\mathcal K\) define two class operators.

1. \(Q(\mathcal K)\) consists of the surjective homomorphic images \(f:P\twoheadrightarrow S\) of countably generated subsemigroups \(P\subseteq\prod_{i\in I}K_i\), where \(I\) is nonempty and at most countable and each \(K_i\in\mathcal K\), subject to the condition
   \[
   \forall a\in P\ \exists i\in I\ \forall b\in P:\qquad
   \pi_i(a)=\pi_i(b)\ \Longrightarrow\ f(a)=f(b). \tag{1}
   \]
   Thus at each element some coordinate projection has a fiber contained in the quotient fiber at that element. Its choice may depend on the element. In this definition the projections \(P\to K_i\) may have proper image.
2. \(D(\mathcal K)\) consists of direct limits of diagrams of members of \(\mathcal K\) indexed by a nonempty \(\aleph_1\)-directed partially ordered set, meaning every countable subset has an upper bound. Connecting maps are semigroup homomorphisms. In particular, this operation permits unions over such directed families of subsemigroups.

**Theorem.** Write \(\mathsf I(\mathcal K)\) for the class of semigroups satisfying all identical inclusions valid in \(\mathcal K\). Then

\[
\boxed{\mathsf I(\mathcal K)=D(Q(\mathcal K)).} \tag{2}
\]

Consequently \(\mathcal K\) is an inclusive variety if and only if it is closed under \(Q\) and \(D\). The pair of closure conditions is irredundant.

## Preservation

Let \(u\mathrel{\widehat\in}V\) hold in every member of \(\mathcal K\) and let \(f:P\twoheadrightarrow S\) exhibit \(S\in Q(\mathcal K)\). Given an evaluation \(h:X^+\to S\), lift the values of all variables used in \(u\) and \(V\) along \(f\). The lifts define an evaluation \(\widetilde h\) in \(P\) on the words in question. At \(a=\widetilde h(u)\) choose a coordinate \(i\) from (1). The inclusion holds in \(K_i\), so some \(v\in V\) satisfies \(\pi_i(\widetilde h(u))=\pi_i(\widetilde h(v))\). Condition (1) yields \(h(u)=h(v)\). This proves preservation under \(Q\), including all countably generated subsemigroups and their homomorphic images by taking a single factor and the coordinate inclusion.

To check \(D\), recall that at most countably many variables occur across \(u\) and \(V\). Represent their values in the direct limit by elements at stages of the diagram. A common upper stage exists by the countable upper-bound condition. Carry the representatives there along the connecting maps. The inclusion holds at that stage and the equality it supplies passes to the direct limit. Thus both operations preserve every inclusion valid in the input class. This directly gives \(D(Q(\mathcal K))\subseteq\mathsf I(\mathcal K)\).

## Constructing the algebraic representation

First let \(S\in\mathsf I(\mathcal K)\) be countably generated. Choose a surjective evaluation \(s:F\twoheadrightarrow S\) from the free semigroup \(F=X^+\) on a nonempty, at most countable generating alphabet. For each word \(u\in F\), put

\[
V_u=\{v\in F:s(v)\ne s(u)\}.
\]

This set is at most countable. The chosen evaluation in \(S\) witnesses failure of \(u\mathrel{\widehat\in}V_u\). If it held in all members of \(\mathcal K\), it would hold in \(S\) by hypothesis. Hence for each \(u\) choose \(K_u\in\mathcal K\) and an evaluation \(g_u:F\to K_u\) with \(g_u(u)\notin g_u(V_u)\). Equivalently,

\[
g_u(u)=g_u(v)\quad\Longrightarrow\quad s(u)=s(v)\qquad(v\in F). \tag{3}
\]

If \(S\) has one element, all the sets \(V_u\) are empty and any evaluation in any member of a nonempty \(\mathcal K\) has (3). We include the empty disjunction under the finite convention, so the empty input class generates the empty inclusive variety and (2) holds for it as well.

Set \(g=(g_u)_{u\in F}:F\to\prod_{u\in F}K_u\) and \(P=g(F)\). The images of \(X\) generate \(P\), and the factors are indexed by the countable set \(F\). Define \(f(g(v))=s(v)\). If \(g(v)=g(w)\), apply (3) using the coordinate indexed by \(v\) to get \(s(v)=s(w)\). Hence \(f\) is a well-defined surjective homomorphism. At \(a=g(v)\), the coordinate indexed by \(v\) satisfies (1), again by (3). This proves \(S\in Q(\mathcal K)\).

Now let \(S\in\mathsf I(\mathcal K)\) have any cardinality. Inclusion validity restricts to subsemigroups: an evaluation in a subsemigroup takes every word value in that subsemigroup, and the equality found in \(S\) holds there too. Every countably generated subsemigroup of \(S\) therefore belongs to \(\mathsf I(\mathcal K)\) and hence to \(Q(\mathcal K)\). The partially ordered family of these subsemigroups, using containment, has an upper bound for each countable subfamily. Take the subsemigroup generated by the union of countably many countable generating sets. Their directed union is \(S\), proving membership in \(D(Q(\mathcal K))\) and finishing the proof of (2).

## Irredundancy and scope

Closure under \(Q\) alone does not imply closure under \(D\). The class of countable semigroups, including finite ones, is \(Q\)-closed because a countably generated semigroup and its quotient are countable. The semigroup of finite nonempty subsets of an uncountable set under union is the direct limit of its versions on countable nonempty subsets of that set. The latter index family has an upper bound for every countable subfamily. The direct limit is uncountable, as it contains all singletons.

Closure under \(D\) alone does not imply closure under \(Q\). The class of semigroups containing an idempotent is \(D\)-closed because a canonical homomorphism sends an idempotent from any stage to an idempotent in the limit. The singleton-factor construction in \(Q\) includes the subsemigroup of positive integers of the additive nonnegative integers. The former has no idempotent and the latter has one. This gives an irredundant pair of operations in the sense that neither can be deleted from the characterization.

Ordinary unrestricted products fail to preserve identical inclusions. The inclusion \(x\mathrel{\widehat\in}\{x^3,x^4\}\) holds in the cyclic group \(C_2\) via \(x=x^3\) and in \(C_3\) via \(x=x^4\). A pair of generators in \(C_2\times C_3\) has order 6 and satisfies neither equality.

Condition (1) also permits more than subsemigroups and quotients of individual factors. Let \(N_j\) be the \(j\)-element null semigroup with all products equal to a distinguished zero. For each \(a\in N_3\), partition \(N_3\) into \(\{a\}\) and its complement. The resulting two-element quotient is isomorphic to \(N_2\). The three quotient maps jointly embed \(N_3\) in \(N_2^3\). At each embedded element the quotient associated to that element has a singleton fiber, so the inverse isomorphism to \(N_3\) meets (1). Thus \(N_3\in Q(\{N_2\})\), while taking subsemigroups and quotients of \(N_2\) cannot increase its cardinality.

The representation uses the same left-hand word across the disjunction, as required in the notebook. The earlier study of nonelementary inclusive varieties distinguishes the elementary case and uses ordinary direct limits in criteria for nonelementarity. The direct-limit argument here uses a countable upper-bound condition to preserve inclusions with countably many variables. The closure formula combines that condition with (1). Badia and Marcos’s Theorem 4.5 treats first-order universal positive disjunctions in an equality-free signature without function symbols. Here the formulas involve semigroup terms, equality and potentially countably many words and variables. [Bratchikov and Mashevitzky (2025), §3](https://doi.org/10.1007/s00012-025-00887-7) [Badia and Marcos (2018), Theorem 4.5](https://doi.org/10.1007/s00012-018-0522-z)
