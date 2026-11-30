# The three-negative-step sum for Hill operators

## Question and result

Djakov and Mityagin, *Combinatorial identities related to eigenfunction decompositions of Hill operators: Open Questions*, §6 Question 6, ask for the asymptotics of \(B_3(2m+1)\) in equations (21)–(27). For a walk from \(-n\) to \(n\) with precisely three steps of size \(-2\) and every other step of size \(+4\), admissibility means every intermediate vertex \(j\) differs from \(\pm n\). The walk contributes the product of \(1/(n^2-j^2)\) over its intermediate vertices. The coefficient \(B_3(2m+1)\) factors out the common Fourier monomial \(a^3b^{m+2}\) from the weight polynomial in (21). The question also asks whether \(|B_3(2m+1)|\ge C^m/m!\) for some absolute \(C>0\). [Primary paper, p. 5](https://arxiv.org/pdf/1210.0835#page=5)

For every integer \(m\ge2\), writing \((u)_k=u(u+1)\cdots(u+k-1)\), the exact result is

\[
 B_3(2m+1)=
 \frac{192(m+2)^2}
 {16^{m+4}m^2(m+1)^2(2m-1)(2m+3)(m+2)!(1/2)_m}.
\]

Consequently,

\[
 B_3(2m+1)\sim
 \frac{3\sqrt{\pi}}{4096}\,
 \frac{16^{-m}}{(m!)^2m^{11/2}}.
\]

For every \(C>0\) the ratio to \(C^m/m!\) tends to zero, so the suggested lower bound fails. The exact sum is positive for \(m\ge2\).

## Proof

Fix \(m\ge2\), put \(n=2m+1\) and \(N=m+2\). Each walk has \(N\) positive steps and three negative steps. At a prefix with \(u\) positive steps and \(d\) negative steps the vertex is \(j=-n+2(2u-d)\). Its denominator is

\[
n^2-j^2
 = 16 (u-d/2)(m+1/2-u+d/2).
\]

Strip one factor \(16^{-1}\) from the weight at each intermediate vertex. There are \(m+4\) such vertices in each walk. The resulting factors are signed, since the walk may venture outside \([-n,n]\).

For \(0\le b\le N\) let \(H_b\) be the weight of the all-positive prefix ending at \((u,d)=(b,0)\), including the weight at the final vertex when \(b>0\). Let \(U_b\) be the sum of the similarly weighted admissible prefixes ending at \((b,1)\), with exactly one negative step. A prefix may start at \(-n\), and all its following vertices, including its last, must avoid \(\pm n\). Thus

\[
 H_b=\frac{1}{b!\prod_{i=1}^{b}(m+1/2-i)},\qquad H_0=1.
\]

The endpoint \((m+1,1)\) is forbidden because it corresponds to \(j=n\). With \(U_{-1}=0\), conditioning on the last step gives

\[
U_b=\frac{U_{b-1}+H_b}{(b-1/2)(m+1-b)}
\quad (0\le b\le m),\qquad
U_{m+1}=0,\qquad U_N=-\frac{2}{2m+3}H_N.
\]

For \(0\le b\le m\), one obtains

\[
 U_b=\lambda(2b-m)H_b,\qquad \lambda=\frac{2}{m(m+1)}.
\]

At \(b=0\) the recurrence gives \(-2/(m+1)\). For the induction step, use \(H_{b-1}=b(m+1/2-b)H_b\). The required identity after multiplication by \(m(m+1)\) is

\[
 2(2b-m)(b-1/2)(m+1-b)
 =2(2b-2-m)b(m+1/2-b)+m(m+1).
\]

Each complete walk splits immediately before and after its second negative step. If this step is at \(u=b\), its prefix is counted by \(U_b\). Reverse the suffix and reflect its vertices \(j\mapsto-j\). The resulting prefix starts at \(-n\), has \(N-b\) positive steps and one negative step, and contributes to \(U_{N-b}\). The two prefix weights together include exactly the intermediate-vertex weights of the walk, since the endpoints of the middle step are distinct intermediate vertices. Conversely each ordered pair of these prefixes gives a unique admissible walk by undoing the reflection and reversal and inserting that step. Hence

\[
16^{m+4}B_3(2m+1)=\sum_{b=0}^N U_bU_{N-b}.
\]

Extend the expression \(\widetilde U_b=\lambda(2b-m)H_b\) to all \(0\le b\le N\). Put \(c=1/2-m\). Then \(H_b=(-1)^b/[b!(c)_b]\) and

\[
 \frac{H_bH_{N-b}}{H_N}
  =(-1)^b\binom Nb\frac{(-3/2)_b}{(c)_b}
  =(-1)^b\binom Nb\frac{(c+b)_{m-2}}{(c)_{m-2}}.
\]

For the first equality, cancel the factorials and use
\((c+N-b)_b=(5/2-b)_b=(-1)^b(-3/2)_b\).
The second follows from \(c+(m-2)=-3/2\) and the two ways of splitting \((c)_{m-2+b}\). The remaining factors in \(\widetilde U_b\widetilde U_{N-b}/[(-1)^b\binom Nb]\) form a polynomial in \(b\) of degree at most \(m\). The alternating binomial sum of a polynomial of degree less than \(N\) vanishes, as follows by taking its \(N\)-th forward difference. Therefore the convolution with both factors replaced by \(\widetilde U\) is zero.

The only altered unordered pairs are \(\{0,N\}\) and \(\{1,N-1\}\). Since \(U_{N-1}=0\), the actual sum is

\[
 2U_0U_N-2\widetilde U_0\widetilde U_N
       -2\widetilde U_1\widetilde U_{N-1}.
\]

Using \(H_1=2/(2m-1)\) and \(H_{N-1}=-(3/2)(m+2)H_N\), division by \(H_N\) gives

\[
 \frac{8}{(m+1)(2m+3)}
 +\frac{8(m+4)}{m(m+1)^2}
 +\frac{24(2-m)(m+2)^2}{m^2(m+1)^2(2m-1)}
 =\frac{144(m+2)^2}{m^2(m+1)^2(2m-1)(2m+3)}.
\]

The defining product gives \(H_N=4/[3(m+2)!(1/2)_m]\). This yields the exact formula. Finally, \((1/2)_m=(2m)!/(4^m m!)\sim m!/\sqrt{\pi m}\) by Stirling's formula, and \((m+2)!\sim m^2m!\). Substitution yields the claimed asymptotic. Comparing with \(C^m/m!\) leaves a reciprocal factorial that dominates every fixed exponential, by the ratio test.

## Verification and prior work

Run `python3 verify.py` in this directory. The standard-library checker compares the formula with direct admissible word enumeration for \(2\le m\le14\) and with a separate rational dynamic program in the original \(j\)-coordinate for \(2\le m\le89\). The proof above establishes the formula for every \(m\ge2\).

`HillWalks.lean` certifies the prefix identity, the degree bound and the full alternating convolution cancellation, and the rational simplification of the boundary terms. From the repository root, run `python3 tools/lean_check.py submissions/solutions/FORM-21885/artifacts/aghilliotti-hill-walk-cancellation/HillWalks.lean` with the repository's pinned Lean and Mathlib.

The earlier Math. Ann. article by the same authors proves cancellation for the one-negative-step sum \(B_1\). The companion paper's antiperiodic result treats potentials \(ae^{-2ix}+be^{2six}\) with integer \(s\ge3\). The calculation here concerns the three-negative-step coefficient at \(s=2\) and makes no assertion about the complete root-function system. [Earlier article](https://arxiv.org/abs/0911.3218) [Companion paper, §3](https://arxiv.org/pdf/1210.3907#page=13)

Unsolved Science PR #1860 concerns Proposition 3(a) of the primary paper. The target here is the separate §6 Question 6. [PR #1860](https://github.com/Okidoki9903/unsolved-science/pull/1860)
