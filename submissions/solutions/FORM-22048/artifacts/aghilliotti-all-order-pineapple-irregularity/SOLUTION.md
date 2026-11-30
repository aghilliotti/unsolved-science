# The most irregular connected graph at every order

For a finite simple connected graph $G$, let $\rho(G)$ denote its largest adjacency eigenvalue and put
$$
I(G)=\rho(G)-\frac{2|E(G)|}{|V(G)|}.
$$
The unique maximizer up to isomorphism is a pineapple. The size of its clique is 2 for orders 3 to 7, 5 for orders 8 and 9, and $\lceil n/2\rceil+1$ for $n\ge10$. At orders 1 and 2 the unique connected graph gives the answer.

This settles the all-order form of Conjecture 3 in Tait–Tobin's paper. Their Theorem 27 proves the pineapple structure for sufficiently large orders and attributes the optimization within pineapple graphs to Aouchiche et al. The earlier fixed-edge threshold reduction is due to Brualdi and Solheid. Stevanović recently classified the maximizers at each fixed order and size. Aouchiche et al. also give the local Perron product rule and report the small cases as AutoGraphiX evidence. Their original Conjecture 1 specifies the clique size for $n\ge10$. The proof below compares different edge counts directly and covers every order. The source's two other conjectures concern planar and outerplanar graphs. Their all-order resolutions are due to Liu et al. and Lin–Ning, respectively. [Tait–Tobin](https://doi.org/10.1016/j.jctb.2017.04.006) [Aouchiche et al.](https://doi.org/10.1016/j.ejor.2006.12.059) [Lin–Ning](https://arxiv.org/abs/1912.11627) [Liu et al.](https://arxiv.org/abs/2607.19268) [Stevanović](https://arxiv.org/abs/2610.34905v3)

## From all connected graphs to the tested profiles

For each fixed order and edge count, maximizing irregularity is equivalent to maximizing the adjacency spectral radius in the same connected class. Brualdi and Solheid's Theorem 2.1 says that every connected fixed-order, fixed-edge-count maximizer admits a labeling with stepwise adjacency (1.1), including all cases of equality. The order and edge count of a graph in this problem meet their hypotheses. Thus every irregularity maximizer is stepwise after relabeling. [Brualdi–Solheid, Theorem 2.1 and condition (1.1)](https://ftp.gwdg.de/pub/EMIS/journals/PIMB/053/n053p045.pdf)

In that labeling, let q be the largest size for which the consecutive indices q−2 and q−1 are adjacent, with indices starting at zero. The first q vertices form a clique. An edge between two later vertices would force an edge between q−1 and q, contradicting maximality of q. The same implication excludes all edges from q−1 to later vertices. Since the graph is connected, its last vertex has an earlier neighbor, and stepwiseness makes vertex 0 universal. Thus the remaining vertices have degrees from 1 to q−1. For each later vertex the neighbors form an initial segment of the clique. The neighborhoods are nested as the later vertex index increases, again by (1.1). This makes the zero-excess case a pineapple, with all leaves adjacent to the same clique vertex.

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

For each order the Python verifier evaluates every pineapple clique size. For a trial $x\ge a$, put $r_0=x-a$. The sign of
$$
r_0(a+r_0)(a+1+r_0)-L(1+r_0)
$$
gives the comparison with the true radius, since $r_0/(1+r_0)$ and the two positive factors form a strictly increasing product on $r_0\ge0$. For $L=0$ the root is $r_0=0$. Bisection on a dyadic grid checks each lower and upper endpoint exactly. The largest lower objective exceeds every other upper objective, so even possible equality at a closed lower endpoint causes no ambiguity. The program verifies the stated winning clique size for every order.

For every remaining connected threshold profile, the total degree excess is an integer $1\le t\le L(a-1)$. The C++ checker visits all **172,061,505** triples $(n,a,t)$ and tests the trace margin at each. If $t$ is a multiple of $a-1$, use $E\ge0$. Otherwise some independent degree is strictly between 1 and $a$, so its contribution alone gives $E\ge a-2$. Lean verifies this dichotomy for every degree list. All evaluated denominators are positive, and all successful comparisons are strict.

Only $(n,a,t)=(9,3,2)$ survives. The count equations give exactly the degree multisets $(1,1,1,2,2)$ and $(1,1,1,1,3)$. The clique neighborhoods are initial segments, so each multiset determines its matrix up to relabeling. The two exact rational clique Schur complements have positive LDL pivots. Both profiles therefore lose strictly.

The C++ verifier uses signed 128-bit integers, with undefined-behavior sanitization and immediate termination on a violation. The dyadic scale is $2^{24}$, so $n<2^8$, the denominator scale is below $2^{32}$, and the target numerator is below $2^{40}$. The edge-count term is at most $n(n-1)$, so the trial numerator is below $2^{41}$. The three integer terms of the margin numerator have absolute values below $2^{124}$, $2^{113}$, and $2^{104}$. Their sum has absolute value below $2^{125}$. The expressions computed in the smaller C++ integer type before widening are bounded by $2^{17}$.

## Reproduction and theorem coverage

The published Brualdi–Solheid theorem covers all maximizers in the source domain. The Lean file verifies its stepwise labeling to actual clique/independent graph reindexing, the exact adjacency quadratic form and average degree, the trace upper inequality for the Rayleigh quotient of every competing graph, and the strict winner's lower comparison. It composes those links with the unbounded parity-specific profile estimates and checks that the degree-one equality case is a pineapple. The finite C++ and Python verifiers check every profile at orders below 256, including all candidate brackets and both exceptional matrices. The usual Rayleigh characterization of the largest eigenvalue of a symmetric matrix applies to the exact adjacency matrices throughout.

From the artifact directory run `python3 verify.py` with GCC, Python 3 and SymPy 1.14. From the repository root run

```sh
python tools/lean_check.py --require-compile submissions/solutions/FORM-22048/artifacts/aghilliotti-all-order-pineapple-irregularity/Tail.lean
```
