# Two counterexamples for primitive tensors

This resolves Question 4.2 and Conjecture 4.5 in Section 4 of Yuan, He and You's 2014 preprint. Question 4.2 asks whether the set of local primitive degrees of a primitive tensor is an integer interval. Conjecture 4.5 asserts that a nonnegative tensor is primitive exactly when it is irreducible and is locally primitive at some index. The first assertion fails with arbitrarily many missing degrees. The reverse implication of the second assertion fails in dimension and order three. [Source preprint, Section 4](https://arxiv.org/html/1408.3457v1#S4)

## Tensor support and local degree

Number the indices of a tensor of order \(m\) and dimension \(n\) from \(0\) to \(n-1\), and write \(V=\{0,\ldots,n-1\}\). Set every tensor entry to zero except the entries specified below, which are one. A rule \((i_2,\ldots,i_m)\to i\) denotes \(a_{i i_2\cdots i_m}=1\). A string of rules with the same inputs may specify several output indices.

The support map \(F(S)\) consists of the indices \(i\) for which a rule with output \(i\) has all its inputs in \(S\). For the product convention in the source, \(F^k(\{j\})=\{i:(M(A^k))_{ij}>0\}\), by its equation (2.2). The local degree \(\gamma_j(A)\) is the least positive \(k\) for which this set is \(V\). The source's Propositions 2.2 and 2.3 give primitivity when every singleton reaches \(V\). In both constructions \(F(V)=V\), so the common degree can also be read directly by taking the maximum local degree. By Definition 4.3, irreducibility is equivalent to \(F(S)\nsubseteq S\) for every nonempty proper \(S\subset V\), by taking \(S\) to be the complement of the set in that definition. [Support recursion and definitions](https://arxiv.org/html/1408.3457v1#S2)

## Arbitrarily large gaps in one primitive tensor

For any \(n\ge4\), take an order-three tensor with the following rules.

| Inputs | Outputs |
| --- | --- |
| \((j,j)\) for \(0\le j<n-1\) | \(0,1\) |
| \((n-1,n-1)\) | All of \(V\) |
| \((0,i-1)\) for \(2\le i<n\) | \(i\) |

The local degree at \(n-1\) is one. For every \(j<n-1\), the first support is \(F(\{j\})=\{0,1\}\). For \(1\le r<n-1\), the rule with equal inputs \((n-1,n-1)\) is unavailable on \(\{0,\ldots,r\}\). Among the pair rules precisely the ones with \(2\le i\le r+1\) apply. Consequently
\[
F(\{0,\ldots,r\})=\{0,\ldots,r+1\}.
\]
Induction gives \(F^k(\{j\})=\{0,\ldots,k\}\) for \(1\le k\le n-1\). Thus the tensor is primitive, and its local degree set is exactly \(\{1,n-1\}\). The integers from 2 through \(n-2\) are missing. For instance, dimension four gives degrees \((3,3,3,1)\).

## Irreducible and locally primitive with a periodic singleton

In order and dimension three, take
\[
 (0,0)\to 0,1,2,\qquad (1,1)\to2,\qquad
 (2,2)\to1,\qquad (1,2)\to0.
\]
A proper subset containing 0 maps to \(V\). The singleton \(\{1\}\) maps to \(\{2\}\) and vice versa. The pair \(\{1,2\}\) yields 0 by the mixed rule. Every nonempty proper subset therefore has an output outside itself. The tensor is irreducible, and \(\gamma_0=1\). Starting at 1, the support alternates between \(\{1\}\) and \(\{2\}\) indefinitely. This tensor is nonprimitive. In the forward implication, primitivity gives all local degrees, and a closed proper nonempty \(S\) would trap every singleton in \(S\). Thus the forward implication holds.

The failure occurs in every dimension \(n\ge3\) and order \(m\ge3\). For an order-three construction, let \(r\) be any integer from 1 through \(n-2\). Each singleton indexed by \(0,\ldots,r-1\) has a diagonal rule yielding all of \(V\). The other singleton indices form one directed cycle using their diagonal rules. Each pair of distinct input indices has a rule yielding all of \(V\). Every proper set of size at least two maps to \(V\), and each singleton has an output outside itself. Exactly \(r\) indices are locally primitive. This gives every possible count for an irreducible, nonprimitive tensor that is locally primitive at some index. Indeed, every failing singleton \(\{j\}\) has an output \(i\ne j\) by irreducibility. If \(i\) were a successful starting index, monotonicity of \(F\) would make \(F^k(F(\{j\}))\) contain \(F^k(\{i\})=V\) for some \(k\), a contradiction. Therefore there are at least two failing indices. In particular, dimension three is smallest for a counterexample. For either construction, extend the order by repeating the final rule input. A support set enables exactly the same rules, so every orbit and irreducibility test remain valid.

## Verification and references

The Lean file defines the order-three support map by quantifying over both input indices. It checks the entire gap family, including first attainment of the claimed degrees, and checks irreducibility and the permanently periodic orbit of the three-dimensional example. The Python verifier independently runs the rules and checks first attainment for dimensions 4–64 and every proper nonempty set in the three-dimensional example. Run both as shown in the accompanying README.

The set in Question 4.2 is the set of degrees within one tensor. Question 4.12 concerns the spectrum across distinct nonprimitive tensors. The 2018 paper by You, Chen and Yuan proves dimension-two and strong-primitivity results, including a dimension-two criterion using the majorization matrix. [Journal version of the source](https://doi.org/10.1016/j.laa.2015.04.009), [You, Chen and Yuan, 2018](https://doi.org/10.1155/2018/5241490)

Pearson's earlier dimension-two tensor is irreducible and has a period-two singleton orbit. Both singleton orbits are periodic in that example, so neither index is locally primitive. The construction above retains a periodic orbit and supplies a locally primitive root in the same irreducible tensor. [Pearson, Section 2](https://arxiv.org/html/1004.2423v1#S2)
