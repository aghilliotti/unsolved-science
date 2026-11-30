# The most irregular connected graph at every order

For a finite simple connected graph $G$, let $\rho(G)$ denote its largest adjacency eigenvalue and put
$$
I(G)=\rho(G)-\frac{2|E(G)|}{|V(G)|}.
$$
The unique maximizer up to isomorphism is a pineapple. The size of its clique is 2 for orders 3 to 7, 5 for orders 8 and 9, and $\lceil n/2\rceil+1$ for $n\ge10$. At orders 1 and 2 the unique connected graph gives the answer.

This settles the all-order form of Conjecture 3 in Tait–Tobin's paper. Their Theorem 27 proves the pineapple structure for sufficiently large orders and attributes the optimization within pineapple graphs to Aouchiche et al. The earlier fixed-edge threshold reduction is due to Brualdi and Solheid. Stevanović recently classified the maximizers at each fixed order and size. Aouchiche et al. also give the local Perron product rule and report the small cases as AutoGraphiX evidence. Their original Conjecture 1 specifies the clique size for $n\ge10$. The proof below compares different edge counts directly and covers every order. The source's two other conjectures concern planar and outerplanar graphs. Their all-order resolutions are due to Liu et al. and Lin–Ning, respectively. [Tait–Tobin](https://doi.org/10.1016/j.jctb.2017.04.006) [Aouchiche et al.](https://doi.org/10.1016/j.ejor.2006.12.059) [Lin–Ning](https://arxiv.org/abs/1912.11627) [Liu et al.](https://arxiv.org/abs/2607.19268) [Stevanović](https://arxiv.org/abs/2610.34905v3)

## Structure forced by edge changes

Let $G$ be a maximizer on $n\ge3$ vertices, and let $v>0$ be a Perron eigenvector of its adjacency matrix. Choose $u$ with $v_u$ maximum. If a vertex $z$ fails to be adjacent to $u$, let $y$ be the predecessor of $z$ on a shortest $u$-to-$z$ path. Delete $yz$ and add $uz$. This preserves connectivity. If $yz$ is a bridge, $u$ is in the component of $y$ after its deletion. The new Rayleigh quotient at $v$ increases by $2v_z(v_u-v_y)/\|v\|^2$. Even if this difference is zero, the largest eigenvalue increases strictly because $v$ cannot be an eigenvector of the new matrix at its old eigenvalue: its row at $u$ increases by $v_z>0$. The edge count is unchanged, a contradiction. Thus $u$ is universal.

Write $\mu=\|v\|^2/n$. An edge $yz$ away from $u$ with $v_yv_z<\mu$ could be removed to increase $I$ by the Rayleigh bound. A missing edge with $v_yv_z>\mu$ could be added for the same reason. If $v_yv_z=\mu$, either modification would leave the Rayleigh bound for $I$ unchanged but increase it strictly after reoptimizing the eigenvector. Indeed $v$ cannot be an eigenvector after the modification: its unchanged row at $u$ would force the same eigenvalue, while the row at $y$ changes. Therefore for vertices $y,z\ne u$, adjacency is equivalent to $v_yv_z>\mu$, with no equality.

The vertices away from $u$ with $v_y>\sqrt{\mu}$ form a clique and the rest form an independent set. Include $u$ in the clique. If some independent vertex is joined to the whole clique, add one such vertex to the clique. The result is a maximum clique $C$ of size $a+1$, and its complement is still independent. Each independent vertex has a degree $d_i$ in $[1,a]$, since degree $a+1$ would enlarge the clique. A pineapple is the case $d_i=1$ for every $i$, since then all of these leaves are adjacent to $u$.

## A certificate from the clique block

Set $L=n-a-1$, $D=\sum_i d_i=L+t$, and $t=\sum_i(d_i-1)$. The average degree is $[a(a+1)+2D]/n$. For a trial value $C_*$ of $I$, take
$$
x=C_*+\frac{a(a+1)+2D}{n},\qquad \delta=x-a .
$$
We use the test only when $\delta>0$. Write $P$ for the clique-to-independent incidence matrix. Taking the Schur complement of the independent diagonal block in $xI-A_G$ shows that $\rho(G)\le x$ if and only if
$$
S-PP^{\mathsf T}\succeq 0,\qquad S=x(x+1)I-xJ .
$$
Here $S$ is positive definite and $S^{-1}=[I+J/\delta]/[x(x+1)]$. A sufficient condition is $\operatorname{tr}(S^{-1} PP^{\mathsf T})\le1$. To see this, conjugate by $S^{-1/2}$ and bound the largest eigenvalue of a positive semidefinite matrix by its trace. A column with $d_i$ ones contributes $(d_i+d_i^2/\delta)/[x(x+1)]$. Consequently it suffices that
$$
M+\frac{E}{x+1}\ge0,\qquad
M=x(x-a)-D+\frac{La}{x+1},\qquad
E=\sum_i(d_i-1)(a-d_i).
\tag{1}
$$
When all degrees equal 1 this trace test gives the exact spectral radius, because the incidence block then has rank one. If $L>0$ and $a\ge1$, the difference $r_0=\rho(\mathrm{PA}(n,a+1))-a>0$ is the unique positive solution of
$$
r_0(a+r_0)(a+1+r_0)=L(1+r_0).
\tag{2}
$$
The factor $r_0/(1+r_0)$ and both other factors are strictly increasing. When $L=0$ the radius is $a$.

## Orders at least 256

Let $b=n/2$, $a_0=\lceil b\rceil$, $e=a_0-b$, and $L_0=n-a_0-1$. Use the rational lower bound
$$
r=\frac{L_0}{(a_0+4/n)(a_0+1+4/n)-L_0}
$$
for the positive root of (2) associated with $a_0$. In (2), testing $r_0=4/n$ makes the left side at least $(4/n)b(b+1)=n+2$, while the right side is at most $(n/2)(1+4/n)=n/2+2$. Thus the actual root is strictly less than $4/n$. Rearranging (2) shows $0<r<r_0$. We take $C_*=a_0+r-[a_0(a_0+1)+2L_0]/n$, strictly less than the value of the proposed pineapple.

For any $a$ put $s=a-b$, $B=s(s-1)-e(e-1)$, and $\eta=br$. Then $B\ge0$, since $s$ is integral at even orders and half-integral at odd orders. The following identities follow by inserting $D=L+t$:
$$
\delta=r+\frac{B+2t}{n}>0,\qquad
M=\delta^2+s\delta+\frac{B}{2}+\eta-\frac{L(\delta+1)}{a+\delta+1}.
\tag{3}
$$
We will also use $1-4/b\le\eta\le1$. The denominator of $r$ is at least $b(b+1)-(b-1)=b^2+1$, and at most $b^2+2b+6$ by $a_0\le b+1/2$ and $b\ge128$. The numerator of $br$ is between $b(b-3/2)$ and $b(b-1)$. Direct multiplication gives the bounds on $\eta$.

If $s\ge3/2$, the ratio $L/(a+\delta+1)\le1$. Also $B\ge1$ for the allowed values of $s$. Equation (3) gives $M\ge\delta^2+(s-1)\delta+1/2-4/b>0$.

Suppose instead that $s\le-3/2$, and set $h=-s$. First take $h\le b/2$. The ratio in (3) is at most
$$
R=\frac{b+h-1}{b-h+1}=1+d,\qquad
0\le d\le 4(h-1)/b.
$$
Completing the square in $\delta$ gives
$$
M\ge\frac{h^2-1}{4}-\frac4b-
\left( \frac{(h+3)d}{2}+\frac{d^2}{4}\right).
$$
In obtaining this bound we used $B=h^2+h+e(1-e)\ge h^2+h$. The parenthesized term is at most $(h^2-1)/4$ times $16/b+16/b^2$, by inserting the bound on $d$ and using $h\ge1$. With $h\ge3/2$ and $b\ge128$, the resulting lower bound is strictly positive. For $h>b/2$, use $\delta\ge h^2/(2b)$, so $a+\delta+1\ge b/2+1$ and $L/(a+\delta+1)<4$. Completing the square with this bound in (3) gives $M\ge h^2/4-3h/2-8+\eta>0$, since $h>64$.

The remaining possibilities are $s=-1,0,1$ for even $n$, and $s=-1/2,1/2$ for odd $n$. Here the ratio in (3) is at most 1. Thus
$$
M\ge \delta^2+(s-1)\delta+B/2-4/b\ge -1/4-4/b.
\tag{4}
$$
For the last inequality, the minima over $\delta\ge0$ of the quadratics before the common $-4/b$ are $0,-1/4,0,-1/16,-1/16$, respectively.

If an independent degree lies strictly between 1 and $a$, then $E\ge a-2$. When $M\le0$, (4) also gives $\delta<3$, by its first bound and $s\ge-1$, $B\ge0$. Hence $E/(x+1)\ge(b-3)/(b+5)>1/4+4/b$. This proves (1). We are left with degrees from $\{1,a\}$, so $t=y(a-1)$ where $y$ is the number of degree-$a$ vertices. If $y\ge2$, then $\delta\ge2-4/b$; in all five small-$|s|$ cases the quadratic in (4) before $-4/b$ is at least $(\delta-1)^2$ when $\delta\ge1$. Consequently $M>0$.

The remaining checks use $y=1$, and $y=0$ except for $a=a_0$. Each is one rational expression $M$ in $m=\lfloor n/2\rfloor$. The denominator is positive at $m\ge128$ by the displayed positive denominators in (1)–(3). The eight numerator polynomials have strictly positive coefficients after the substitution $m=128+z$. The accompanying exact polynomial verifier constructs the rational expression and checks these signs. Thus every profile other than the proposed pineapple has $I\le C_*<I(\mathrm{PA}(n,a_0+1))$. The profile with $a=a_0$ and $y=0$ is the pineapple itself.

## Orders 3 through 255

The finite verifier brackets each pineapple spectral radius within $2^{-56}$ by bisection using (2). Each order has a unique highest pineapple certificate whose lower value exceeds every other pineapple's upper value. These winners have the clique sizes stated at the start. For testing the other degree profiles, $C_*$ is the winning lower value. For $t>0$, the resulting $x$ exceeds $a$, since $C_*$ is at least the lower bound obtained from the pineapple using that clique and that lower eigenvalue bound is at least $a$.

At each fixed $n,a$, the first expression $M$ in (1) is strictly convex in the real variable $t$. With $x=x_0+2t/n$, one can write it as $x(x-a)-t-L+La/(x+1)$; both the quadratic and reciprocal terms have nonnegative second derivative and the quadratic's is positive. Therefore binary search on successive integer differences finds the minimum on $1\le t\le L(a-1)$. If the minimum is nonpositive, two binary searches find the endpoints of the contiguous nonpositive interval. This exhausts all integer $t$ which require a sharper bound.

Writing $v=t\bmod(a-1)$, every degree profile has $E\ge v(a-1-v)$. Indeed fixing $\sum(d_i-1)=t$, minimizing $E$ amounts to maximizing the sum of squares of $d_i-1$. If two entries are interior, take one unit from the smaller and give it to the larger. This increases the sum of squares. Repetition leaves at most one interior entry and gives the stated bound. With this sharpening, the only remaining case is $n=9,a=3,t=2$. There are exactly two profiles, with independent degrees $(1,1,1,2,2)$ and $(1,1,1,1,3)$. All of the comparisons use strict positivity, including when an eigenvalue equals its lower bracket. In each profile the neighbors form nested prefixes of the ordered clique by the eigenvector threshold condition. The test directly checks that both clique Schur complements are positive definite by exact rational elimination.

The same prefix condition used in the last check holds in the structural reduction. Indeed each independent vertex sees exactly the clique vertices above its product threshold, together with the universal vertex. If an independent vertex was added to form a maximum clique, it sits last in the ordering and the other independent vertices have no edges to it.

The finite order verifier uses exact Python-integer and rational arithmetic. The tail coefficient verifier likewise uses polynomial arithmetic over the integers and rational numbers. The reduction to the threshold structure and the Schur complement arguments above establish coverage of arbitrary connected simple graphs.


## Reproduction and Lean scope

Run `python verify.py` from this artifact directory with Python 3 and SymPy 1.14. The eight polynomial checks assert the numerator coefficients are strictly positive and each cleared denominator factor has nonnegative coefficients and a positive constant coefficient. The finite checker uses strict inequalities for every competing profile, even when the winning dyadic bracket is attained, and asserts every winning clique size.

`Tail.lean` checks the unbounded scalar inequalities (1)–(4), including denominator positivity, the eight polynomial identities, and the reduction from arbitrary degree lists to the intermediate and endpoint cases. Its theorems `tail_even_degree_profiles` and `tail_odd_degree_profiles` cover every nonwinning degree profile at every applicable integer order. The graph reduction and Schur complement argument are proved above. The Python checker verifies the remaining bounded orders. From the repository root run:

```sh
python tools/lean_check.py --require-compile submissions/solutions/FORM-22048/artifacts/aghilliotti-all-order-pineapple-irregularity/Tail.lean
```
