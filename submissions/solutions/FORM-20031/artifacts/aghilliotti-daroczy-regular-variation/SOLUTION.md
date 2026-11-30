# A regularly varying solution of Daróczy’s equation with no reciprocal form

Baron and Jarczyk, *Recent results on functional equations in a single variable, perspectives and open problems*, Aequationes Mathematicae **61** (2001), 1–48, §6, equation (6.1) and printed page 22, ask about uniqueness among regularly varying solutions of
$$
f(x)=f(x+1)+f(x(x+1)),\qquad x>0 .
$$
The functions $f(x)=C/x$ solve the equation. We construct a positive continuous solution, regularly varying of index $-1$, for which $xf(x)$ has limit inferior $1$ and limit superior $3$. This answers the regular-variation question. It leaves the separately posed question about globally convex solutions open here. [Publisher DOI](https://doi.org/10.1007/s000100050159) · [Readable text of the survey](https://doczz.net/doc/7837098/survey-paper-recent-results-on-functional-equations-in)

## 1. An averaging operator

For real $x>0$ and integer $k\ge0$, let
$$
J_k(x)=(x+k)(x+k+1),\qquad
b_k(x)=\frac{x}{x+k},\qquad
p_k(x)=\frac{x}{J_k(x)}=b_k(x)-b_{k+1}(x).
$$
The weights are positive and sum to $1$. For a bounded real function $g$ on $(0,\infty)$ define
$$
(Pg)(x)=\sum_{k\ge0}p_k(x)g(J_k(x)).
$$
Every bounded fixed point $g=Pg$ gives a solution $f(x)=g(x)/x$. Indeed, division by $x$ gives
$$
f(x)=\sum_{k\ge0} f(J_k(x)).
$$
This sum is absolutely convergent since $|f(J_k(x))|\le \|g\|_\infty p_k(x)/x$. Its first term is $f(x(x+1))$, and the remaining sum equals $f(x+1)$ by $J_{k+1}(x)=J_k(x+1)$.

For $x\ge1$ set $A_k(x)=\log((x+k+1)/x)$. These quantities are nonnegative, $A_0(x)\le 1$, and
$$
b_{k+1}(x)(A_{k+1}(x)-A_k(x))
\le \frac{x}{(x+k+1)^2}\le p_k(x)
$$
by $\log(1+s)\le s$ for $s\ge0$. Thus
$$
p_k(x)A_k(x)\le b_k(x)A_k(x)-b_{k+1}(x)A_{k+1}(x)+p_k(x).
$$
Summing up to $N-1$ telescopes. The finite partial sums of $p_k A_k$ are bounded by $2$, so the series converges and its sum is at most $2$.

## 2. A fixed point that retains its phase at infinity

Take $c=2\pi/\log 2$ and
$$
H(x)=2+\cos\bigl(c\log\log(\max(2,x))\bigr).
$$
For $x\ge2$, the inequalities
$$
2\log x\le \log J_k(x)\le 2\log x+2A_k(x)
$$
and the Lipschitz bound for cosine give
$$
|H(J_k(x))-H(x)|\le \frac{c A_k(x)}{\log x}.
$$
To see the periodic cancellation, replacing $\log x$ by $2\log x$ adds exactly $2\pi$ to the cosine argument. The remaining argument difference is bounded by $c\log(1+A_k(x)/\log x)\le c A_k(x)/\log x$. Averaging yields $|(PH)(x)-H(x)|\le 2c/\log x$.

Define a positive function
$$
B(x)=
\begin{cases}
1/\log x & (x\ge2),\\
(2/\log 2)\exp(3/x)&(0<x<2).
\end{cases}
$$
For every $x>0$ and $k\ge0$ we have $B(J_k(x))\le B(x)/2$. When $x\ge2$, use $J_k(x)\ge x^2$. When $x<2\le J_k(x)$, use $B(J_k(x))\le1/\log2\le B(x)/2$. When both arguments are below $2$, use $J_k(x)\ge x(x+1)$ and
$$
3/x-3/J_k(x)\ge3/(1+x)>1,
$$
so the ratio of exponentials is at most $e^{-1}<1/2$.

Write $C=2+2c$ and $H_m=P^mH$. The functions $H_m$ all take values in $[1,3]$. The preceding estimates give $|H_1-H_0|\le CB$, also on $(0,2)$ because there the left side is at most $2$ and $B\ge2$. The positive weights and the contraction for $B$ give, by induction,
$$
|H_{m+1}(x)-H_m(x)|\le C 2^{-m}B(x).
$$
The series of successive differences converges absolutely at every positive $x$ and uniformly on each compact subset of $(0,\infty)$. Let $g=\lim_m H_m$. Dominated convergence for the fixed summable weights at each $x$ yields $Pg=g$. Each $H_m$ is continuous by induction. Indeed, for $0<a\le x\le b$ one has $p_k(x)\le (b/a)p_k(a)$, which gives a uniform summable majorant for the continuous summands of $PH_m$. Thus $g$ is continuous and
$$
1\le g(x)\le3,\qquad |g(x)-H(x)|\le 2CB(x).
$$

## 3. Regular variation and nonuniqueness

Fix $\lambda>0$. As $x\to\infty$,
$$
\log\log(\lambda x)-\log\log x
=
\log\left(1+\frac{\log\lambda}{\log x}\right)\to0.
$$
Consequently $H(\lambda x)-H(x)\to0$. The error bound implies $g(\lambda x)-g(x)\to0$, and $g(x)\ge1$ then gives
$$
\frac{f(\lambda x)}{f(x)}=\frac{g(\lambda x)}{\lambda g(x)}\longrightarrow\lambda^{-1}.
$$
Along $x_m=\exp(2^m)$ the phase is $3$, and along $y_m=\exp(2^m\sqrt2)$ it is $1$. The approximation error tends to zero on both sequences. These limits and the global bounds imply the claimed limit inferior and superior of $xf(x)$, and rule out $f(x)=C_0/x$.

## Prior work and replay

The survey’s Theorem 6.1 attributes positive oscillating solutions of the discrete recurrence to Laczkovich and Redheffer’s 1991 paper. Its Theorem 6.2 credits Baron with reciprocal rigidity when $xf(x)$ has a limit, including an assumed infinite limit. Neither hypothesis describes the positive continuous example above. Jarczyk’s earlier *On a problem of Z. Daróczy*, Remark 2, distinguishes the discrete convexity result from the real-variable question. Bartłomiejczyk’s *Some Remarks on the Daróczy Equation* (1995), Theorems 1 and 7, gives general extensions and proves a separate limiting-rigidity result. The novelty claim concerns the real-variable regular-variation question and the prescribed oscillation in the rescaled solution. The 1991 Laczkovich–Redheffer paper was available through its bibliographic record and the survey’s precise description of the discrete theorem. [Laczkovich–Redheffer DOI](https://doi.org/10.1007/BF02227438) · [Jarczyk’s full paper](https://journals.us.edu.pl/index.php/AMSIL/article/view/14285) · [Bartłomiejczyk’s full paper](https://journals.us.edu.pl/index.php/AMSIL/article/download/14207/10932/40635)

The Lean file proves the existence theorem directly for positive real inputs. It verifies the telescoping weights, weighted logarithmic estimate, convergence, continuity, exact functional equation, regular variation and exclusion of every reciprocal solution. Run the repository's Lean 4.36.0 checker with its pinned Mathlib cache.
