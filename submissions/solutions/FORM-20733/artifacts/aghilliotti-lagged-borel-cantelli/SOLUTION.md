# The lagged Borel–Cantelli series implication fails at every lag greater than one

Chandra and Rosalsky ask whether, for a fixed integer \(m\ge3\) and an arbitrary sequence of events \(A_n\), convergence of \(\sum_{n\ge1}\mathbb P(A_n)\mathbb P(A_{n+m}^{c})\) implies convergence of at least one of \(\sum_{n\ge1}\mathbb P(A_n)\) and \(\sum_{n\ge1}\mathbb P(A_n^{c})\). The published abstract reports that the authors establish the implication for \(m=1\) and disprove it for \(m=2\). We answer the stated open range and characterize when the lagged series converges. [Chandra–Rosalsky, published article](https://doi.org/10.1080/07362994.2019.1585262) [Public abstract](https://www.researchgate.net/publication/332009036_A_curious_application_of_the_Borel-Cantelli_Lemmas_a_result_of_Barndorff-Nielsen_and_some_open_problems)

The exact question and its hypotheses appear in the DOI-linked published abstract. Access to the article body was unavailable.

## Counterexample for every \(m\ge2\)

On \([0,1]\) with Lebesgue probability measure, define \(A_n=[0,p_n)\), where
\[
p_n=\begin{cases}1-2^{-n},&m\mid(n-1),\\2^{-n},&m\nmid(n-1).\end{cases}
\]
All event probabilities are strictly between zero and one. If \(m\mid(n-1)\), the product \(p_n(1-p_{n+m})\) is at most \(2^{-(n+m)}\). Otherwise it is at most \(2^{-n}\). Thus the lagged series is bounded by the sum of a convergent geometric series. The infinitely many indices \(n\equiv1\pmod m\) have \(p_n\ge1/2\), while the infinitely many indices \(n\equiv2\pmod m\) have \(1-p_n\ge1/2\). Both marginal series therefore diverge.

## Exact criterion for the lagged series

Let \(m\ge1\) and \(p_n\in[0,1]\). The sum of \(p_n(1-p_{n+m})\) is finite if and only if, in each residue class modulo \(m\), either the sum of \(p_n\) or the sum of \(1-p_n\) is finite. The choice can depend on the residue class.

For necessity, restrict to one residue class and write its consecutive probabilities as \(q_j\). A transition from \(q_j\ge1/2\) to \(q_{j+1}<1/2\) contributes at least \(1/4\) to the sum of \(q_j(1-q_{j+1})\), so only finitely many such transitions can occur. Beyond the last, either all terms stay below \(1/2\), or the sequence at some point reaches \(1/2\) and stays at or above it. In the first case, eventually \(q_j\le2q_j(1-q_{j+1})\). In the second case, eventually \(1-q_{j+1}\le2q_j(1-q_{j+1})\). These inequalities prove the claimed summability on the residue class. For sufficiency, \(q_j(1-q_{j+1})\) is bounded by both \(q_j\) and \(1-q_{j+1}\). Finite initial terms have no effect, and the number of residue classes is finite. This also gives the positive implication at \(m=1\).

## Verification

`LaggedSummability.lean` verifies the measurable-event construction on the unit interval with Lebesgue probability measure. It proves that for each integer \(m>1\) the displayed sequence, indexed from zero with the same residue pattern, stays strictly between zero and one, has summable lag products, and has two nonsummable marginal series. The residue-class proof above gives the criterion for arbitrary sequences.
