# Sharp exponents for the convex integral ratio

Kashuri and Liko's Open Problem 2 asks when
\[
 \frac{\int_a^b f(x)\,dx}{\int_a^b h(x)\,dx}
 \ge
 \frac{\left(\int_a^b \varphi(f(x))g(x)\,dx\right)^\delta}
 {\left(\int_a^b \varphi(h(x))g(x)\,dx\right)^\lambda}.
\tag{1}
\]
This is Liu, Ngô and Huy's Open Problem 6, equation (35). On each fixed interval \(a<b\), the exact universal exponent range on the domain of nonnegative numerator moments and positive denominator moments is \(\delta=\lambda\ge1\). A positive numerator moment already ensures a positive denominator moment, even when the evaluated integrands change sign. No exponent pair gives a defined and valid quotient for every convex \(\varphi\) permitted by the question as written. All integrals use the unnormalized measure \(dx\). [Kashuri and Liko, p. 878](https://files.ele-math.com/articles/jmi-10-70.pdf#page=2) [Liu, Ngô and Huy, p. 211](https://files.ele-math.com/articles/jmi-03-20.pdf#page=11)

Use the comparison class in Theorem 10 in 2009 and Theorems 1.2 and 2.2 in 2016. The functions \(f,g,h\) are continuous and strictly positive on \([a,b]\), with \(f\le h\), \(f/h\) nonincreasing, and \(f,g\) nondecreasing. Let \(\varphi\) be a real convex function on \([0,\infty)\) with \(\varphi(0)=0\). Write
\[
 R=\frac{\int_a^b f}{\int_a^b h},\qquad
 U=\int_a^b\varphi(f)g,\qquad V=\int_a^b\varphi(h)g.
\]
On the domain \(U>0\), and also on the larger domain \(U\ge0,\ V>0\), the exact universal condition for \(R\ge U^\delta/V^\lambda\) is
\[
 \delta=\lambda\ge1 .
\tag{2}
\]

## Proof

First prove \(U/V\le R\), including signed integrands with positive moments. Convexity and \(\varphi(0)=0\) imply that \(t\mapsto\varphi(t)/t\) is nondecreasing for \(t>0\). For \(0<s\le t\), write \(s=(s/t)t+(1-s/t)0\) to obtain \(\varphi(s)\le (s/t)\varphi(t)\). Thus, for
\[
 k(x)=\frac{\varphi(f(x))}{f(x)}g(x),
\]
if \(k(x)>0\) then \(k(y)\ge k(x)\) for all \(y\ge x\). Both factors are positive and nondecreasing on that part of the interval. Let \(m=U/\int_a^b f>0\). Every negative value of \(k-m\) precedes every positive value. Let \(c=\sup(\{a\}\cup\{x\in[a,b]:k(x)<m\})\). Every point where \(k<m\) lies at or to the left of \(c\), and every point where \(k>m\) lies at or to its right. Put \(w=h/f\), which is nondecreasing. Then \((k-m)(w-w(c))\ge0\) everywhere. Since \(\int_a^b (k-m)f=0\), integration against \(f(x)\,dx\) gives \(\int_a^b (k-m)h\ge0\). Now \((\varphi(h)/h)g\ge k\) pointwise, so \(V\ge\int_a^b kh\ge m\int_a^b h\). This proves \(0<U/V\le R\le1\).

For example, on \([0,1]\) take \(\varphi(t)=t^2-\tfrac54t\), \(f(x)=1+x\), \(h(x)=2(1+x)\), and \(g(x)=1\). The ratio \(f/h\) is constant and \(\varphi(f(x))\) is negative for \(x<1/4\), positive for \(x>1/4\). The moments are \(U=11/24>0\) and \(V=67/12>0\).

If \(\delta=\lambda\ge1\), then \((U/V)^\delta\le U/V\). The same sufficiency holds for \(U=0<V\), using \(0^\delta=0\). Necessity follows using \(\varphi(t)=t\) and constant functions. Take \(f=h=1\) and \(g=c/L\), with \(L=b-a\) and \(c>0\). This gives \(R=1\) and \(U=V=c\). Validity for every \(c>0\) forces \(\delta=\lambda\). Then take \(f=r\), \(h=1\), and \(g=1/L\) for any \(r\in(0,1)\). The inequality is \(r\ge r^\delta\), which forces \(\delta\ge1\).

If “increasing” and “decreasing” are read strictly, the necessary bounds follow from uniform limits of strictly monotone data. After translating and rescaling the argument to \(t=(x-a)/L\), use \(f(t)=r+\varepsilon t\), \(h(t)=1+2\varepsilon t\), and \(g(t)=c/L+\varepsilon t\), with \(1/2<r\le1\). Then \(f,g\) increase strictly, \(f/h\) decreases strictly, and \(f\le h\). Taking \(\varepsilon\downarrow0\) gives both constant tests using \(r=1\) or \(r<1\). Real powers are continuous at the limiting positive moments.

### The quotient over the full printed class

The positive-moment tests force any universal pair to satisfy (2). For every such pair the permitted choice \(\varphi\equiv0\) makes the denominator zero. This rules out a defined and valid quotient over the full printed class, including under strict monotonicity.

Even requiring both bases to be nonzero does not suffice if negative moments are allowed. For \(L=b-a\), take \(f=1,\ h=2,\ g=1/L\), and \(\varphi(t)=t^2-3t\). Then \(R=1/2\) and \(U=V=-2\). For every common exponent for which \((-2)^\delta\) is defined and nonzero, including all positive integers, the quotient is \(1\).

A strict-monotonicity version of this signed example uses \(f=1+\varepsilon t,\ h=2+3\varepsilon t,\ g=1/L+\varepsilon t\) with \(t=(x-a)/L\), and
\[
 \varphi(s)=s^2-c_\varepsilon s,\qquad
 c_\varepsilon=
 \frac{\int_a^b (h-f)(h+f)g}{\int_a^b (h-f)g}.
\]
Here \(f,g\) increase strictly, \(f/h\) decreases strictly, and \(f<h\). The choice of \(c_\varepsilon\) gives \(U=V\). As \(\varepsilon\downarrow0\), \(c_\varepsilon\to3\) and both moments tend to \(-2\), so both are negative for sufficiently small \(\varepsilon>0\). Since \(R<1\), the quotient again fails whenever defined.

## Earlier results and verification

Liu, Ngô and Huy's Theorem 10 and Kashuri and Liko's Theorem 1.2 print the common-exponent-one comparison under convexity alone. The signed example above contradicts their unrestricted statements. For positive moments, the proof here uses a threshold of \((\varphi(f)/f)g\) because that product need not be nondecreasing where it is negative. [Liu, Ngô and Huy, Theorem 10](https://files.ele-math.com/articles/jmi-03-20.pdf#page=10) [Kashuri and Liko, Theorem 1.2](https://files.ele-math.com/articles/jmi-10-70.pdf#page=1)

Kashuri and Liko's Theorem 2.2 proves equal-exponent sufficiency for positive \(\varphi\). Its unequal-exponent conditions impose additional moment scales. Dahmani and Bounoua use the same types of sufficient conditions in their fractional extensions, Theorems 3.1–3.2. [Kashuri and Liko](https://files.ele-math.com/articles/jmi-10-70.pdf#page=3) [Dahmani and Bounoua, pp. 91–93](https://repository.utm.md/bitstream/handle/5014/18644/ROMAI_2018_v14_n1_p43_62.pdf?isAllowed=y&sequence=1#page=93)

The same source's Open Problem 1 is the power-integral inequality treated in FORM-20539. That submission's manuscript includes the unrestricted and integral-tail classifications and a counterexample to the 2016 Theorem 2.1. [Prior submission #2361](https://github.com/Okidoki9903/unsolved-science/pull/2361)

The Lean theorems `QiRatio.problem_two_positive_moments` and `QiRatio.problem_two_nonnegative_numerator` prove the equivalences above on arbitrary \([a,b]\) with \(a<b\). The theorem `QiRatio.convex_ratio_positive_moment` proves denominator positivity and the base ratio inequality. `QiRatio.problem_two_no_literal_exponents` proves the zero-denominator obstruction and `QiRatio.problem_two_negative_moments` verifies the signed example on \([0,1]\). The strict-monotonicity argument appears above.

From the repository root, with the pinned Mathlib cache installed, run

```sh
python tools/lean_check.py --require-compile submissions/solutions/FORM-20742/artifacts/aghilliotti-sharp-convex-integral-ratio/RatioProof.lean
```
