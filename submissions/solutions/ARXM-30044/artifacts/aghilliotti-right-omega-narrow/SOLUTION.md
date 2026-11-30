# A right ω-bounded paratopological group that fails left ω-boundedness

Guran's Problem 10 in [Banakh, Choban, Guran and Protasov, *Some Open Problems in Topological Algebra*](https://arxiv.org/abs/1202.1619v1) asks if right ω-boundedness implies left ω-boundedness for paratopological groups. It does not. The group below is Hausdorff. We use the source's order of products: right ω-bounded means \(G=UF\) for some countable \(F\) for each identity neighborhood \(U\), while left ω-bounded means \(G=FU\).

## An ordered set and a group action

Let \(L=\omega_1\times\mathbb Q\) with lexicographic order. There is a countable coinitial subset \(C=\{(0,-n):n\in\mathbb N\}\). Every countable subset of \(L\) has a strict upper bound: take a countable ordinal greater than every first coordinate used. The order automorphisms of \(L\) act transitively. For any \(a=(\alpha,q)\), its strict initial segment is a countable dense linear order without endpoints, hence isomorphic to \(\mathbb Q\) by Cantor's back-and-forth theorem. Its strict final segment consists of the tail of the rationals in the \(\alpha\)-th block and all later blocks. The first tail is itself isomorphic to \(\mathbb Q\), and the block index order \([\alpha,\omega_1)\) has type \(\omega_1\), since it is uncountable and every proper initial segment is countable. The final segment is thus isomorphic to \(L\). Combining the initial- and final-segment isomorphisms for two selected points gives an order automorphism carrying one to the other.

Fix \(o\in L\). For each \(a\in L\), choose an order automorphism \(t_a\) with \(t_a(o)=a\). Let \(G\) be the free group on the symbols \(s_{a,n}\) for \(a\in L\), \(n\in\mathbb N\). Define an action by the group homomorphism \(\pi:G\to\operatorname{Aut}(L)\) taking \(s_{a,n}\) to \(t_a\). In what follows write \(g(a)\) for \(\pi(g)(a)\), with the usual composition order \((gh)(a)=g(h(a))\). For any finite subset \(J\) of the generators, let \(r_J\) be the retraction onto the free subgroup on \(J\) obtained by sending all other generators to the identity, and put \(K_J=\ker r_J\). The quotient image \(r_J(G)\) is countable because reduced words on a finite alphabet form a countable set. The action of \(K_J\) remains transitive, since for every \(a\) some generator \(s_{a,n}\) lies outside \(J\) and sends \(o\) to \(a\). The family of \(K_J\) separates group elements: a nontrivial word uses finitely many generators, and the corresponding retraction fixes that word.

## The topology is Hausdorff and paratopological

For a finite \(A\subset L\), let \(U_A=\{g:g(a)\leq a\text{ for all }a\in A\}\). Use \(B_{A,J}=U_A\cap K_J\) as identity neighborhood bases, and their left translates as a base for the topology of \(G\).

Each \(B_{A,J}\) contains the identity and is a subsemigroup. Indeed, if \(h(a)\le a\) and \(g(a)\le a\), then \(g(h(a))\le g(a)\le a\) because \(g\) is increasing. Taking unions of the finite sets \(A\) and \(J\) refines two such basic sets. If \(z\in xB_{A,J}\), then \(zB_{A,J}\subset xB_{A,J}\) by the subsemigroup property. These facts establish the claimed base and the identity neighborhoods. Because the \(K_J\) are normal and the action preserves order, \(gB_{A,J}g^{-1}=B_{g(A),J}\). To check multiplication at \((g,h)\) for the neighborhood \(ghB\), take neighborhoods \(g(hBh^{-1})\) of \(g\) and \(hB\) of \(h\). Their product lies in \(ghBB\subset ghB\). Thus multiplication is jointly continuous. Since the \(K_J\) separate distinct group elements, two such elements lie in different open left cosets of some \(K_J=B_{\varnothing,J}\). The topology is Hausdorff.

## Right and left countable covers

For a basic neighborhood \(B_{A,J}\) with \(A\ne\varnothing\), let \(a_*=\max A\) and \(a^*=\min A\). For every quotient value \(v\in r_J(G)\) and every \(c\in C\), choose \(f_{v,c}\in G\) with
\[
r_J(f_{v,c})=v,\qquad f_{v,c}^{-1}(a_*)=c.
\]
Such a choice exists. Take any preimage \(d\) of \(v\), write a prospective choice as \(f=kd\), and use transitivity of \(K_J\) to obtain \(k^{-1}(a_*)=d(c)\).

Given \(g\in G\), choose \(c\in C\) with \(c\le g^{-1}(a^*)\), and use \(f=f_{r_J(g),c}\). Then \(gf^{-1}\in K_J\). For every \(a\in A\), the order inequalities give
\[
(gf^{-1})(a)\le (gf^{-1})(a_*)=g(c)\le a^*\le a.
\]
Thus \(gf^{-1}\in B_{A,J}\), and \(G=B_{A,J}F\) for the countable set \(F=\{f_{v,c}\}\). If \(A\) is empty, take one representative per quotient value. All identity neighborhoods contain a basic one, which proves right ω-boundedness.

Use \(U_{\{o\}}\) to test left ω-boundedness. For any countable \(F\subset G\), the set \(\{f(o):f\in F\}\) has a strict upper bound \(d\). By transitivity, choose \(g(o)=d\). If \(g=fu\) for \(f\in F\), \(u\in U_{\{o\}}\), then \(g(o)=f(u(o))\le f(o)\), contradicting the choice of \(d\). Thus \(G\ne FU_{\{o\}}\) for every countable \(F\).

The corresponding assertion for topological groups is true by continuous inversion. The example uses only the jointly continuous multiplication required in Guran's question, and satisfies Hausdorff separation as well.

Ravsky records Guran's question with left and right exchanged in *Paratopological groups, II*, Question 2.2. The same counterexample with opposite multiplication answers that version. Ravsky's Proposition 2.1 gives the left-to-right implication for Baire paratopological groups. [Ravsky, 2002](https://matstud.org.ua/texts/2002/17_1/93_101.pdf)
