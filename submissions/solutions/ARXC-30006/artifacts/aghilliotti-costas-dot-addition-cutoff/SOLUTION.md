# The five Costas dot-addition constructions have bounded order

All five dot-addition procedures in §3.2.2 of Drakakis's *Open problems in Costas arrays* fail once the underlying field has at least $2^{100}$ elements. This answers the explicit finite-cutoff question in Problem 11 of §5.2. In particular each of the five procedures produces only finitely many Costas arrays. The cutoff is uniform over primitive elements, phases and both translation offsets. [Drakakis, arXiv:1102.5727v1, §§3.2.2 and 5.2](https://arxiv.org/pdf/1102.5727#page=11)

A Costas array has distinct oriented differences between distinct pairs of its dots. Coordinates below are zero-based. All displacements used to refute this property will be equal as integer vectors on the finite board. Field computations first identify possible collisions in the cyclic coordinates, and interval conditions ensure that they remain collisions on the finite board.

The two patterns with freely translated gaps are Scott Rickard's $RW_0$ and $RG_1$. The source records previous searches through order 300, with successful instances at small orders. Also relevant are the original report of the two Rickard constructions and the precise taxonomy of the five procedures. [Rickard, *Searching for Costas arrays using periodicity properties*](https://www.academia.edu/24718390/Searching_for_Costas_arrays_using_periodicity_properties) · [Drakakis, Iorio and Rickard, 2011, Section 3](https://doi.org/10.3934/amc.2011.5.69)

## 1. Character estimates for the interval conditions

For an interval $I$ in the cyclic group of order $M$, write $1_I$ as a sum of characters with normalized Fourier coefficients. The coefficient of the trivial character is $|I|/M$. For a nonzero frequency whose distance from zero is $j\le M/2$, the geometric-series formula and $\sin(\pi j/M)\ge 2j/M$ give a coefficient of modulus at most $1/(2j)$. Consequently its Fourier coefficient norm is at most $2+\log M$. Translations, reflections and multiplication of the log coordinate by a unit preserve this bound. The coefficient norm of a product is at most the product of the norms, since its coefficients are convolutions. These estimates also apply to intervals of residues modulo a prime with the additive characters.

We use the following two standard complete-sum estimates. They are the $d=1$ cases of Theorems 4.5 and 4.6 of Fu and Wan.

- If a rational function $F$ has at most $s$ distinct finite zeros and poles and is not a power of exponent $\operatorname{ord}(\chi)$ over an algebraic closure, the complete multiplicative sum $\sum_x\chi(F(x))$, over the finite points where $F$ is nonzero and finite, has magnitude at most $(s-1)\sqrt q$.
- For the mixed sum $\sum_x\chi(F(x))\psi(G(x))$, suppose $\psi$ is a nontrivial additive character and $G$ cannot be written $H^p-H$ over an algebraic closure in characteristic $p$. The bound is $(D_1+D_2+D_3+D_4-1)\sqrt q$, with $D_1$ the sum of the degrees of the distinct irreducible polynomial factors of $F$, $D_2=\max(0,\deg G)$, $D_3$ the reduced denominator degree of $G$, and $D_4$ the sum of the degrees of the other distinct denominator factors of $G$. A simple pole certifies the required hypothesis, since a pole of $H^p-H$ has order divisible by $p$.

In these statements a finite puncture excluded in addition to the standard sum domain changes the estimate by at most one. [Fu and Wan, *A Class of Incomplete Character Sums*, Theorems 4.5–4.6](https://arxiv.org/pdf/1303.3650#page=15)

For each count below all nonconstant Fourier terms have complete sums of magnitude at most $5\sqrt q$, and the coefficient norm of all products is at most $(2+\log q)^4$. The main terms will be at least $q/2^{16}$ for $q\ge 2^{100}$. This dominates $5\sqrt q(2+\log q)^4$. Take $b=\lfloor\log_2 q\rfloor\ge100$. Then $2+\log q<b+3$ since $\log 2<1$. The sufficient squared inequality $25\cdot 2^{32}(b+3)^8<2^b$ holds at $b=100$. Its left-hand side grows by a factor at most $(104/103)^8<2$ at each increment, while the right-hand side doubles. Thus it is enough to establish the stated main term and character bound.

## 2. The Welch constructions

Let $p$ be prime, $m=p-1$, and $\alpha$ a generator of $\mathbb F_p^\times$. All the translated Welch candidates with the added dot in the final column can be written
$$
P=(m,t),\qquad (i,[t+A\alpha^i]_p)\quad(0\le i\le m-1),
$$
where $A\ne0$, $0\le t\le p-1$, and $[\cdot]_p$ denotes the residue in $\{0,\ldots,p-1\}$. This includes Rickard's $RW_0$ with the source restrictions on $t$. It also includes $W_0$ after reversing the columns, which replaces the primitive element by its inverse.

Choose $d$ from $[1,\lfloor m/16\rfloor]$. Put $x=\alpha^d$ and choose $j$ modulo $m$ from
$$
\alpha^j=-\frac1{x(x-1)}.
$$
We want $j$ in $[\lceil m/4\rceil,\lfloor m/2\rfloor]$, so $j$ and $j+d$ are valid old column indices. Let $Q$ be the old dot in column $m-d$, and let $R,S$ be the old dots in columns $j,j+d$. Their two horizontal displacements $P-Q$ and $S-R$ are $d$. The ordinate of $Q$ is $t+A/x$ modulo $p$, while the ordinates of $R$ and $S$ are $t-A/[x(x-1)]$ and $t-A/(x-1)$ modulo $p$. Hence both displacements have vertical residue $-A/x$.

Let $\gamma$ be the representative of $A/x$ specified as follows. If $t\le (p-1)/2$, require $\gamma$ to be a positive integer in $[p/8,p/4]$ and the actual ordinate of $R$ to be in $[p/2,3p/4]$. If $t>(p-1)/2$, require $-\gamma$ to be in $[p/8,p/4]$ and the ordinate of $R$ to be in $[p/4,p/2]$. In both cases, $t+\gamma$ and $R_y-\gamma$ lie in $[0,p-1]$ for $p\ge16$. They represent exactly $Q_y$ and $S_y$. Thus $P-Q=S-R$ as integer vectors, and the pairs are distinct since $P$ is the added dot and $R,S$ are old dots.

It remains to find such an $x$. Count over $\mathbb F_p\setminus\{0,1\}$ the simultaneous conditions on $d,j,\gamma,R_y$. They are two multiplicative log-interval conditions and two additive residue-interval conditions. For $p\ge2^{100}$ their respective densities are at least $1/32,1/8,1/16,1/8$. The trivial Fourier term is consequently at least $p/2^{16}$, using $p-2\ge p/2$.

For the other Fourier terms, take $\chi$ of order $m$ and the additive character $\psi(s)=\exp(2\pi i s/p)$. The multiplicative rational function has the form
$$
F(x)=(-1)^v x^{u-v}(x-1)^{-v}
$$
with $u,v$ the two log frequencies. If both additive frequencies vanish and $(u,v)\ne(0,0)$ modulo $m$, a valuation at 0 or 1 is nonzero modulo $m$. The pure multiplicative estimate applies, with at most two finite factors and two punctures in total. If an additive frequency is nonzero, the additive rational function is
$$
G(x)=r A/x+s\bigl(t-A/[x(x-1)]\bigr).
$$
When $s\ne0$ it has a simple pole at 1, and when $s=0,r\ne0$ it has a simple pole at 0. Its denominator has degree at most two and it has no pole at infinity. The union of the finite multiplicative and additive punctures is contained in $\{0,1\}$. The mixed estimate and the excluded punctures are bounded by $5\sqrt p$. Section 1 now proves existence of a collision for every $\alpha,A,t$ whenever $p\ge2^{100}$.

## 3. The Golomb constructions

Let $q$ be a prime power, $m=q-1$, and $\alpha,\beta$ be primitive elements of $\mathbb F_q$. The old Golomb dots in cyclic coordinates $(x,y)\in(\mathbb Z/m\mathbb Z)^2$ are all solutions of $\alpha^x+\beta^y=1$ with $x,y\ne0$. The translated board in the Rickard construction $RG_1$ has these dots at
$$
([t_1+x]_m,[t_2+y]_m),
$$
for some integer offsets $0\le t_1,t_2\le m-1$, and has the added dot $P=(t_1,t_2)$. This formulation permits every translation, including the corner insertion $G_1$. A $G_0$ candidate, after deleting its last corner dot, still contains exactly that $G_1$ candidate with unchanged displacements. Failure of $G_1$ forces failure of $G_0$.

Choose $a\ne0,1$ in $\mathbb F_q$, let $b=1-a$, and denote the old dot with multiplicative coordinates $(a,b)$ by $Q$. Let $x=\log_\alpha a$, $y=\log_\beta b$ modulo $m$. For each of $x,y$ choose the allowed signed interval as $[1,\lfloor m/32\rfloor]$ if the corresponding $t_i\le(m-1)/2$, and its negative if $t_i>(m-1)/2$. With these signed representatives, both $P+(x,y)$ and $P+(2x,2y)$ are in the integer board. In particular $Q=P+(x,y)$ holds there.

### Odd characteristic

Also require $a\ne1/2$, and put $z=2a-1$. Consider the old dots $R,S$ with multiplicative coordinates
$$
 R=\left(\frac{a^2}{z},-\frac{b^2}{z}\right),\qquad
 S=\left(\frac a z,-\frac b z\right).
$$
Both coordinates are nonzero, and each pair sums to 1, because $a-b=z$ and $a+b=1$. The multiplicative coordinate ratios from $R$ to $S$ are $1/a,1/b$. Consequently $S-R=P-Q=(-x,-y)$ modulo $m$ in both components.

Let $J$ be the integer residues in $[m/8,7m/8]$. Require both
$$
 [t_1-\log_\alpha z]_m\in J,qquad
 [t_2-\log_\beta z+m/2]_m\in J.
$$
The $m/2$ occurs because $-1$ has that logarithm with respect to any generator. The integer coordinates of $R$ are the two residues just specified, plus $2x,2y$ respectively. These sums are on the board, and subtracting $x,y$ respectively remains on the board as well, since $2|x|,2|y|\le m/16$ and $|x|,|y|\le m/32$. Thus the modular displacement equality is again an equality of ordinary integer displacements.

To count candidates, use the two log-interval indicators on $a,b$, and one indicator on $z$ formed by multiplying the two conditions involving $J$. Each constraint on $z$ holds on $|J|$ elements of the multiplicative group, regardless of the generator or the offset. Their intersection has size at least $2|J|-m\ge m/4$ for $m\ge16$. The two allowed small-log intervals each have density at least $1/64$ for $m\ge64$. As a result the trivial Fourier term is at least $q/2^{15}$ for the given range, using $q-3\ge q/2$. The coefficient norm is at most $(2+\log q)^4$.

With all characters expressed as powers of one generator of the character group, any nontrivial resulting frequency triple gives a rational function proportional to
$$
a^{r}(1-a)^s(2a-1)^v .
$$
The finite zero or pole locations $0,1,1/2$ are distinct, and one valuation is nonzero modulo $m$. This gives a complete-sum bound at most $2\sqrt q$ prior to any extra exclusions. Removing any of the three punctures still needed leaves a bound at most $5\sqrt q$. Section 1 proves existence of the required pair of equal differences.

### Characteristic two

Here take $R$ with multiplicative coordinates $(a^2,b^2)$ and take $S=Q$. The pair for $R$ sums to $1$ because squaring is additive. The points $P,Q,R$ have integer coordinates $P,P+(x,y),P+(2x,2y)$ by the signed interval choice. Therefore $P-Q=Q-R$ as integer vectors, for two distinct pairs.

Only the two small-log conditions on $a,b=1-a$ are needed. Their trivial Fourier contribution is at least $q/2^{13}$ for $q\ge2^{100}$, and the coefficient norm is at most $(2+\log q)^2$. Every nonconstant frequency pair has a valuation nonzero modulo $m$ at 0 or 1, so the complete multiplicative estimate gives the required bound of $5\sqrt q$, including excluded finite points. Section 1 again ensures the count is positive.

## 4. Scope and reproducibility

The same field-size bound $2^{100}$ therefore works for $RW_0,W_0,RG_1,G_1,G_0$. Their orders are $p$ for the two Welch constructions and $q-1,q-1,q$ for $RG_1,G_1,G_0$, respectively. Every order produced by these five procedures is less than $2^{100}$. The cutoff is an upper bound. Determining the last successful order for each procedure remains open.

Run `python3 verify.py` for the exact finite-field replay. It compares the collision formulas with a direct repeated-displacement test on 3,115 Welch and 3,613 Golomb candidates, including nontrivial extension fields. Supplementary `CollisionIdentities.lean` checks the field identities, the integer interval inequalities and the dyadic cutoff inequality for every integer $b\ge100$. The all-field proof uses the character-sum estimates above.
