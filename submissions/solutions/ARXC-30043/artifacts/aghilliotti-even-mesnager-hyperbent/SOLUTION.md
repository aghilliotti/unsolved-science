# Hyper-bentness of the even-parameter Mesnager binomials

For even $m\ge2$, among the bent functions in Tang, Han, Wang, Zhang and Qi's Theorem 2, every function is hyper-bent at $m=2$. No member of their binomial family with nonzero coefficients is hyper-bent at any even $m\ge4$. One explicit power permutation proves the negative answer for each $m\ge4$, uniformly in both coefficients.

The remaining question is in §5, p. 10, of *An Open Problem on the Bentness of Mesnager's Functions*, arXiv:2109.13421v1. The authors report negative tests at $m=4,6,8,10$ and conjecture their general pattern. The source already gives one specific negative example in dimension $12$ in Example 9. The published 2023 paper retains the question. Ordinary bentness has already been characterized by the work of Mesnager (necessity) and Tang et al. (sufficiency). [Preprint §5](https://arxiv.org/html/2109.13421v1#S5) [Published version](https://doi.org/10.1016/j.ffa.2023.102170)

## The field and the power permutation

Write $q=2^m$, $Q=q^2$, $N=Q-1$, $F=\mathbb F_Q$, $U=\{y\in F^*:y^{q+1}=1\}$ and $Z=\mathbb F_q^*$. The orders $q+1$ and $q-1$ are coprime, so every $x\in F^*$ has a unique expression $x=yz$ with $y\in U$, $z\in Z$. Set
$$
i=(q-1)/3,\qquad e=N/3=(q+1)i.
$$
The source binomial is $f_{a,b}(x)=\operatorname{Tr}_{F/\mathbb F_2}(ax^{q-1})+\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}(bx^e)$, where $a\in F^*$ and $b\in\mathbb F_4^*$. Here $q\equiv1\pmod3$ since $m$ is even. Thus $\mathbb F_4\subseteq\mathbb F_q$, and $i>0$ is an integer with exactly $m/2$ ones in its binary expansion.

Choose $r\pmod N$ uniquely by
$$
r\equiv1\pmod{q-1},\qquad 2r\equiv i\pmod{q+1}.
$$
Both residues are units since $i$ divides $q-1$, $q+1$ is odd, and $\gcd(q-1,q+1)=1$. In particular $r$ is a unit modulo $N$ and its positive representative defines a permutation $x\mapsto x^r$ of $F$, including $0$. For $x=yz$ the composed function has separated traces
$$
f_{a,b}((yz)^r)=
\operatorname{Tr}_{F/\mathbb F_2}(a y^{-2r})
+\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}(b z^{2i}).
$$
Indeed $z^{q-1}=1$, $y^{q-1}=y^{-2}$, $y^e=1$, and $e\equiv2i\pmod{q-1}$. This reduction holds for every even $m$, including $m$ divisible by four.

## An exact coefficient obstruction

The computation can take place in a finite ring. Choose a primitive element $\gamma$ of $F$, represent $F=\mathbb F_2[X]/(P)$ by any irreducible polynomial of degree $2m$, and let
$$
R=(\mathbb Z/2^{m+1}\mathbb Z)[X]/(\widetilde P),
$$
where $\widetilde P$ is the monic coefficient lift of $P$. The reduction map $R\to F$ has kernel $2R$, and an element of $R$ with nonzero residue is a unit. For the latter assertion lift a residue inverse so the product is $1+2u$ and use the finite geometric inverse. The standard basis of degrees below $2m$ over $\mathbb Z/2^{m+1}\mathbb Z$ shows that $2^s$ is nonzero for $s\le m$.

For any lift $t$ of $\gamma$, put $\Omega=t^Q$. Its residue is $\gamma$. Since $t^N\in1+2R$ and repeated squaring sends $1+2^jR$ into $1+2^{j+1}R$ for $j\ge1$, one has $\Omega^N=1$. Its order is exactly $N$ by reduction. Write $\omega(\gamma^k)=\Omega^k$. This is a multiplicative lift on $F^*$. On each cyclic subgroup of $F^*$, the sum of any nontrivial power of $\omega$ vanishes because its geometric ratio minus $1$ has nonzero residue.

For a Boolean function $h$ write $\psi(t)=(-1)^{\operatorname{Tr}_{F/\mathbb F_2}(t)}$ and $W_h(\beta)=\sum_{x\in F}(-1)^{h(x)}\psi(\beta x)$. For $0<i<N$, summing over nonzero $\beta$ gives the identity in $R$
$$
\sum_{\beta\ne0} W_h(\beta)\omega(\beta)^{-i}
=G(i)S_h(i),\qquad
G(i)=\sum_{t\ne0}\psi(t)\omega(t)^{-i},\qquad
S_h(i)=\sum_{x\ne0}(-1)^{h(x)}\omega(x)^i.
$$
The $x=0$ term vanishes by multiplicative orthogonality. For $x\ne0$, substitute $t=\beta x$, so the two powers of $\omega$ have exactly the displayed signs. If $h$ is bent, each $W_h(\beta)$ is $\pm q$, and hence every $W_h(\beta)$ equals $q$ in $R$. The left side is zero by the same orthogonality.

Take $h(x)=f_{a,b}(x^r)$. Its multiplicative coefficient factors as $S_h(i)=YZ'$ with
$$
Y=\sum_{y\in U}(-1)^{\operatorname{Tr}_{F/\mathbb F_2}(a y^{-2r})}\omega(y)^i,
\qquad
Z'=\sum_{z\in Z}(-1)^{\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}(b z^{2i})}\omega(z)^i.
$$
The constant parts in each factor vanish. Using $(-1)^c=1-2c$ for $c\in\{0,1\}$, we obtain $Y=-2Y_0$, $Z'=-2Z_0$, where the reductions of $Y_0$ and $Z_0$ are
$$
\overline{Y_0}
= \sum_{j=0}^{2m-1}a^{2^j}\sum_{y\in U} y^{i-2r2^j}
= a,
\qquad
\overline{Z_0}
= b\sum_{z\in Z}z^{3i}+b^2\sum_{z\in Z}z^{2i}
= b.
$$
For the first equality only $j=0$ contributes. In fact $2r\equiv i\pmod{q+1}$ is a unit and $2$ has multiplicative order exactly $2m$ modulo $q+1$. Its order divides $2m$, and a proper divisor would be at most $m$, impossible since $2^s-1<q+1$ for $s\le m$. For the second equality use $3i=q-1$ and the degree-two trace $u+u^2$. The nonzero subgroup orders are odd, so each sum at an exponent divisible by the subgroup order equals $1$ after reduction. Both $Y_0$ and $Z_0$ are units.

We next show $G(i)=2^{m/2}u$ for a unit $u$ in $R$. First $G(1)=-2G_0$ where
$$
\overline{G_0}
=\sum_{x\ne0}\operatorname{Tr}_{F/\mathbb F_2}(x)x^{-1}=1.
$$
In the trace expansion only the term with exponent $2^0-1=0$ survives. All single-bit Gauss sums $G(2^s)$ equal $G(1)$ by Frobenius, since the absolute trace is invariant under squaring. For positive integers $j,k$ with disjoint binary supports and $j+k<N$, use
$$
G(j)G(k)=J(j,k)G(j+k),\qquad
J(j,k)=\sum_{x\ne0,1}\omega(x)^{-j}\omega(1-x)^{-k}.
$$
This follows by expanding the left product, removing the pairs with sum zero by multiplicative orthogonality, and parametrizing the other pairs as $(tx,t(1-x))$ for $t\ne0$. The Jacobi sum is a unit, since
$$
\overline{J(j,k)}
=\sum_{x\in F}x^{N-j}(1-x)^{N-k}
=\binom{N-k}{j}\bmod2
=1.
$$
The terms at $0,1$ vanish as the exponents are positive. On expanding the polynomial, its minimum exponent is positive and its maximum is less than $2N$, so only exponent $N$ contributes to the field sum. In characteristic two the coefficient of $X^j$ in $(1+X)^{N-k}$ is $1$ precisely when every bit of $j$ is a bit of $N-k$. This follows by expanding the product of $(1+X^{2^s})$ over the one bits of $N-k$. Since $N$ is the all-one $2m$-bit integer, the condition is equivalent to disjoint binary supports of $j$ and $k$. Induction on the bits of $i$ now proves the stated Gauss factorization. It is also the needed valuation case of Stickelberger's theorem, quoted as Theorem 4 in the source.

We conclude that $G(i)S_h(i)=2^{m/2+2}v$ for a unit $v$. For every even $m\ge4$, $m/2+2\le m$, so this is nonzero in $R$. This contradicts the necessary coefficient identity for bentness. Therefore the chosen unit power makes every function with the given nonzero coefficients fail bentness.

## The boundary at $m=2$

Here $U$ has order $5$ and $Z$ has order $3$. Every unit exponent modulo $5$ is a power of $2$. For any unit $r$ modulo $15$, choose $s\in\{0,1,2,3\}$ with $r\equiv2^s\pmod5$. Frobenius invariance makes the first polar trace of the transformed function equal to the first trace with coefficient $a'=a^{2^{4-s}}$ and the original exponent. On $Z$, the residue of $r$ is $1$ or $2$ modulo $3$, giving the original second exponent with coefficient $b'=b$ or $b^2$, respectively. At zero both powers of the variable remain zero. Thus $f_{a,b}(x^r)=f_{a',b'}(x)$.

The norm of $a'$ is a Frobenius power of the norm of $a$. The Kloosterman value is invariant under Frobenius, by substituting the corresponding Frobenius power in the defining sum and using the trace invariance. Thus if the initial function has Kloosterman value $4$, every unit power remains bent by Theorem 2. For example $a=b=1$ works, since in $\mathbb F_4$ the three terms $\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}(x+1/x)$ with $x\ne0$ all vanish and the Kloosterman sum is $4$.


## Lean verification and independent calculations

`Obstruction.lean` proves `HyperBent.witt_hyperbent_obstruction` for every $m\ge4$ subject to explicit finite-field and Gauss-sum inputs. It checks the twisted Walsh formula, divisibility for a bent function, signal factorization over the subgroups, extraction of the two factors of $-2$, evaluation of their residue sums as $a$ and $b$, and the resulting contradiction. It also checks the absence of a smaller positive Frobenius period modulo $2^m+1$, the reduction of the Teichmüller lift, and the nonvanishing of $2$ in the full Witt ring.

For the Lean statement take the full Witt ring $W(F)$ of $2$-typical Witt vectors, the ring of integers in the unramified extension of $\mathbb Q_2$ with residue field $F$. Its first Witt coefficient is the reduction map, and the character is the $i$th power of the Teichmüller lift. The domain hypothesis in Lean is satisfied by this full ring. The finite polynomial ring used in the preceding written argument gives the separate proof modulo $2^{m+1}$. The required Gauss input in the full ring follows directly from the source's Theorem 4, since $G(i)\equiv2^{m/2}\pmod{2^{m/2+1}}$ and the normalized coefficient reduces to $1$. The CRT choice, identification of the subgroups with the product of orders $q+1$ and $q-1$, trace polynomials and cyclic orthogonality supply the remaining inputs as shown in the written proof. The written proof also establishes the $m=2$ boundary.

Run `python verify.py` for exact independent finite controls. It checks all bent pairs at $m=2,4$ and the coefficient identity at $m=4$ and in five $m=6$ controls. The independent `verify_m6.py` uses NumPy for exact integer operations, found the primitive modulus `0x1fc9` in dimension 12, and enumerated all $12{,}285$ coefficient pairs at $m=6$. Exactly $1{,}170$ were bent, and none of those remained bent after $r=2773$.

## Related work

Mesnager asked the corresponding even-$m$ question for the larger family in Question 5.5.24 of her habilitation thesis, where the first exponent in (5.10) is $d(q-1)$ and $gcd(d,q+1)=1$. Choose a unit $t$ with $dtequiv1pmod{q+1}$ and $tequiv1pmod{q-1}$. Then $f^{(d)}_{a,b}(x^t)=f_{a,b}(x)$, since the first exponent agrees modulo $N$ and the second depends only on the $mathbb F_q^*$ factor. Hyper-bentness is invariant under unit powering, so the same classification answers this broader question. At $m=2$, every unit powering acts on the original coefficients by the Frobenius transformations described above and preserves ordinary bentness as well. [Mesnager, Question 5.5.24](https://www.math.univ-paris13.fr/~mesnager/Publications/HdR-Mesnager.pdf)

Mesnager's earlier hyper-bent constructions include other exponent families. Han and Pu study sums of Dillon-like terms for odd $m$. For the even $m$ here, the term with exponent $(q^2-1)/3$ is outside the multiples of $q-1$. Its trace belongs to the other cyclic factor. The repository's earlier [bentness enumeration](https://github.com/Okidoki9903/unsolved-science/pull/513) and [specification audit](https://github.com/Okidoki9903/unsolved-science/pull/1037) concern ordinary bentness and the truncated catalog description. [Han–Pu 2024](https://arxiv.org/abs/2407.01946)
