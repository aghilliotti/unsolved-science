# Exact solution of Ibn al-Khawwām’s sixth problem

The wording of Problem 6 asks to split ten into two positive rational numbers \(x,y\) for which \(x\sqrt{x}+y\sqrt y\) is a prescribed number \(n\). Derouiche's Section 5.4 asks how to solve the resulting rational problem. The criterion below decides it for every rational target, and reconstructs the unique unordered solution whenever it exists. The only integral target is 28, attained by \(1+9\). [Derouiche, Problem 6, Sections 5.4 and pp. 9–10](https://arxiv.org/abs/2511.08400)

Derouiche summarizes the historical sources, including Abdeljaouad and Hedfi's 1986 treatment, in Section 3. Our comparison uses that published account of the earlier work. Howe, Huffman, Kohlmeyer and Kruer solve the separate Problem 11, whose two squares must each remain a square after adding their own square root. [Derouiche, Section 3](https://arxiv.org/abs/2511.08400) [Howe et al., *A Congruence Obstruction to Ibn al-Khawwām’s Eleventh Problem*](https://hexagonmath.org/pdf/2611.00360v1)

## Reduction and criterion

Derouiche attributes the substitution \(x=A^2,\ y=B^2\) to Mahdi Abdeljaouad. For this substitution to preserve the rational problem, we first show that a rational target forces the two square roots to be rational. [Derouiche, pp. 9–10](https://arxiv.org/abs/2511.08400)

If \(x,y\) are nonnegative rational numbers and \(x+y=10\), put \(u=x\sqrt{x}\) and \(v=y\sqrt y\). The target \(n=u+v\) is positive. The equations \(u^2=x^3\), \(v^2=y^3\) give
\[
u=\frac{n^2+x^3-y^3}{2n},\qquad v=n-u .
\]
Hence a rational target makes \(u,v\) rational. For \(x>0\) we have \(\sqrt{x}=u/x\), and if \(x=0\) its root is zero; the same holds for \(y\). Thus \(A=\sqrt x\) and \(B=\sqrt y\) are nonnegative rationals with \(A^2+B^2=10\) and \(A^3+B^3=n\).

Let \(s=A+B\). Then \(2AB=s^2-10\), so
\[
2n=30s-s^3,\qquad (A-B)^2=20-s^2 .
\tag{1}
\]
Because the endpoints are irrational, any admissible rational \(s\) lies strictly between \(\sqrt{10}\) and \(\sqrt{20}\). Conversely, any rational \(s\) in this interval satisfying (1) with \(20-s^2\) a rational square gives
\[
A=\frac{s+\sqrt{20-s^2}}{2},\qquad
B=\frac{s-\sqrt{20-s^2}}{2},\qquad
(x,y)=(A^2,B^2).
\]
Both \(A,B\) are positive since \(s^2>10\). The displayed equations give \(A^2+B^2=10\) and \(A^3+B^3=n\), proving necessity and sufficiency. The function \(30s-s^3\) is strictly decreasing on the interval, so there is at most one admissible \(s\) and at most one unordered pair for each target.

The source's printed sextic can be avoided entirely. Direct elimination from its system would give \((n-A^3)^2=(10-A^2)^3\), whereas (1) keeps a cubic together with an exact rational square test.

## Exact decision algorithm

Write \(2n=P/Q\) in lowest terms, and suppose \(s=a/b\) in lowest terms with \(b>0\). The numerator of \((30ab^2-a^3)/b^3\) is coprime to \(b\), because it is congruent to \(-a^3\) modulo \(b\). Thus \(Q=b^3\). This yields the following test.

1. If \(Q\) is not a perfect cube, there is no solution. Otherwise set \(b=\sqrt[3]{Q}\).
2. In the integer interval \(\sqrt{10}b<a<\sqrt{20}b\), binary-search the strictly decreasing function \(30ab^2-a^3\) for \(P\). If it never equals \(P\), there is no solution.
3. Check that \(20b^2-a^2\) is an integer square \(D^2\). If so the two parts are \(((a+D)/(2b))^2\) and \(((a-D)/(2b))^2\). Otherwise there is no solution.

All tests use exact integer arithmetic. The search takes \(O(\log b)\) polynomial evaluations, and the full algorithm has polynomial bit complexity in the binary length of the rational input.

If \(n\) is integral, \(Q=1\), hence \(b=1\). The interval for \(a\) contains only 4. Equations (1) give \(n=(120-64)/2=28\), and \(20-a^2=4\), producing \(A,B=3,1\).

The rational targets lie in \((10\sqrt5,10\sqrt{10})\). They are dense there because the rational points on \(A^2+B^2=10\) are dense in the positive arc: the circle has the rational point \((1,3)\), and taking rational slopes through it parametrizes the other points except a limiting tangent case. The continuous strictly monotone cubic then gives density of their targets.

## Exact check

Run python3 verify.py. It generates rational points by chords through \((1,3)\), applies the decision algorithm to their targets, checks the integral interval, and accepts an arbitrary rational target from the command line.
