# Two geometric sequences with incompatible convergence

Murase and Ohta ask in Remark 2, pp. 8–9, whether for every distinct pair \(z_1,z_2\in\mathbb C\) with \(|z_i|>1\), there is a metrizable group topology on \((\mathbb C,+)\), coarser than the Euclidean topology, in which both power sequences converge to zero. They also record Hattori's question about powers of 2 and 3 on \((\mathbb R,+)\). The general assertion is false even when \(z_1=2\) and \(z_2\) is a computable real in \((2,3)\). The particular pair 2 and 3 has the required topology, by extending an integer topology supplied by Skresanov's Theorem 1. [Murase and Ohta, Remark 2](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1107-2.pdf) [Skresanov, Theorem 1](https://arxiv.org/abs/1911.11963)

## Simultaneous convergence fails for some real pairs

If \(x,y>1\) admit increasing exponent sequences \(k_j,n_j\) such that \(x^{k_j}-y^{n_j}\) has a nonzero Euclidean limit \(w\), then their two power sequences cannot converge to zero in any Hausdorff group topology coarser than Euclidean. Indeed, in such a topology their difference converges to zero by continuity of group subtraction. It also converges to \(w\) because the identity from the Euclidean topology is continuous. Hausdorff uniqueness then forces \(w=0\). The argument applies on both \(\mathbb R\) and \(\mathbb C\).

Hattori's earlier Theorem 2 uses uniqueness of limits to rule out a real group topology that also makes multiplication by every real constant sequentially continuous. Remark 2 imposes only the additive group operations. The construction below forces conflicting limits using two power sequences alone. [Hattori (1998), Theorem 2](https://dml.cz/handle/10338.dmlcz/132233)

Fix \(x=2\). For any open subinterval \(I\) of \((2,3)\) and positive cutoff \(T\), there are \(k,n\ge T\) for which \(c_{k,n}=(2^k-1)^{1/n}\in I\). Choose \(t\) in the interior of \(\log_2 I\), take \(k=\lfloor nt\rfloor\), and let \(n\) grow. Then

\[
\log_2 c_{k,n}=\frac{k}{n}+\frac{\log_2(1-2^{-k})}{n}\longrightarrow t.
\]

The function \(y\mapsto 2^k-y^n\) is continuous and strictly decreasing for positive \(y\), and it equals 1 at \(c_{k,n}\). This gives a nested-interval construction using only rational comparisons. Start from \(I_0=[9/4,11/4]\) and \(k_0=n_0=0\). At step \(j\ge1\) enumerate tuples \((k,n,a,b)\) of positive integers \(k>k_{j-1},n>n_{j-1}\) and rational endpoints \(a<b\) in the interior of \(I_{j-1}\). Express the endpoints in lowest terms with positive denominators, and order the tuples by increasing sum of the four numerator and denominator values and the two exponents, breaking ties lexicographically. Select the first tuple with \(b-a\le2^{-j}\) and

\[
|2^k-a^n-1|<2^{-j},\qquad |2^k-b^n-1|<2^{-j}.
\]

Such a tuple exists by the preceding density and continuity arguments. Record \(k_j=k,n_j=n\), and set \(I_j=[a,b]\). All tests involve rational numbers, so each search terminates algorithmically. The intervals have a unique common point \(y\in(2,3)\). Their rational midpoints compute \(y\) to arbitrary precision. Monotonicity gives \(|2^{k_j}-y^{n_j}-1|<2^{-j}\) at every step. The nonzero limit \(1\) proves the negative answer.

The same obstruction holds for a residual set of \(y\in(2,3)\). For each \(j\ge1\) take the union over \(k,n\ge j\) of the relatively open sets defined by \(|2^k-y^n-1|<2^{-j}\). The density of \(c_{k,n}\) with \(k,n\) arbitrarily large makes each union dense. Their intersection is a dense \(G_\delta\) by the Baire theorem. Given any \(y\) in the intersection, select sufficiently large \(j\) at each step to get both exponents larger than those previously chosen. This yields the same limit.

## Powers of 2 and 3 do admit simultaneous convergence

Skresanov's Theorem 1 applied to \(S=\{2,3\}\) gives a Hausdorff group topology \(\sigma\) on \(\mathbb Z\) in which both \(2^n\) and \(3^n\) converge to zero. This topology can be weakened to a Hausdorff metrizable group topology on \(\mathbb Z\). To construct it, enumerate the nonzero integers as \(m_1,m_2,\ldots\), set \(U_0=\mathbb Z\), and recursively choose symmetric \(\sigma\)-open identity neighborhoods \(U_j\) with \(m_j\notin U_j\) and \(U_j+U_j\subseteq U_{j-1}\). The translated neighborhoods give a Hausdorff group topology with countable identity base. For example, the topology on sets declared open by the translated-neighborhood criterion has each \(U_j\) as a neighborhood of zero. Indeed, the set of points \(x\) with \(x+U_i\subseteq U_j\) for some \(i\) is open by the inclusion \(U_{i+1}+U_{i+1}\subseteq U_i\), and contains zero. The Birkhoff–Kakutani theorem gives a compatible translation-invariant metric, which we truncate at 1 to obtain \(d\). Convergence under \(\sigma\) implies convergence in \(d\).

Extend \(d\) from integer increments to the real group by

\[
\rho(x,y)=\inf_{m\in\mathbb Z}\bigl(|x-y-m|+d(m,0)\bigr).
\]

Swapping \(m\) for \(-m\) gives symmetry, and combining the integer choices for two increments gives the triangle inequality. At noninteger increments, \(\rho(x,y)\ge\operatorname{dist}(x-y,\mathbb Z)>0\). If \(x-y=k\ne0\) is an integer, the term \(m=k\) equals \(d(k,0)>0\) and all other terms are at least 1. Thus \(\rho\) is a translation-invariant metric and defines a group topology. Choosing \(m=0\) shows \(\rho(x,y)\le|x-y|\), so it is coarser than Euclidean. For integral \(k\), the inequalities above give \(\rho(k,0)=d(k,0)\). Hence both requested power sequences converge to zero. The construction uses Skresanov's 2020 theorem and a metric extension. Doboš's earlier real-line construction uses a related infimum over integer sums of powers of 2 for the single-sequence case. [Doboš (1996), Example 2](https://web.science.upjs.sk/jozefdobos/wp-content/uploads/2012/02/1996a.pdf)
