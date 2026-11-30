# Global equilibrium for the quartic Freud model with a mass at zero

Let $n\ge1$, $\lambda\ge0$, and let $p_{n,\lambda}$ be the monic polynomial of degree $n$ orthogonal for $e^{-x^4}\,dx+\lambda\delta_0$. We consider the energy (2.5) and the external field (4.4) in §4 of Marcellán–Martínez-Finkelshtein–Martínez-González. The $n$ unit charges can occupy distinct real positions where the external field is finite. At the removable singularity in the cases identified by the authors, use the cancelled field. Sorting the movable charges removes the permutation symmetry. Section 4 asks whether the zeros globally minimize this energy and whether they satisfy the other equilibrium conditions in §2. [Published article, §4](https://doi.org/10.1016/j.cam.2006.10.020) · [Institutional copy](https://e-archivo.uc3m.es/bitstreams/8b68af7f-af5a-4e36-b863-db1686a0058e/download)

**Theorem.** The zeros are the unique ordered global minimizer if $\lambda=0$ or $n$ is odd. If $\lambda>0$ and $n$ is even, the energy has infimum $-\infty$. In fact, from every admissible configuration one particle can move within its original component of the nonsingular real line, holding all others fixed, along a path of strictly ordered configurations whose energy tends to $-\infty$. Thus the one-particle global Nash condition of §2 fails for every positive mass in even degree.

## Positive mass, even degree

The external field is
$$
 V(x)=\frac{x^4}{2}+\frac12\log\left|\frac{Q_4(x,n)}{x^2}\right|.
$$
Theorem 3.1 and Corollary 3.5 of Garrido–Arvesú–Marcellán give the lowering coefficient and the root positions. In positive even degree the quartic is a positive multiple of $(x-r)(x+r)(x^2+b)$ for $r,b>0$. In their notation, $c(n)=-(C_{n+1}+C_n)$ is positive for even $n$: Theorem 3.3 gives $C_{2m}+C_{2m-1}=0$, and the strict inequality immediately after that theorem gives $C_{2m+1}-C_{2m-1}<0$. The quadratic in $x^2$ has roots of opposite signs. Section 5 explicitly allows the movable unit charges at distinct points on the real line and describes the real fixed charges as negative. [Garrido–Arvesú–Marcellán, ETNA 19 (2005), §§3 and 5](https://www.maths.tcd.ie/EMIS/journals/ETNA/vol.19.2005/pp37-47.dir/pp37-47.pdf)

Each component of $\mathbb R\setminus\{-r,0,r\}$ has an attractive endpoint at $r$ or $-r$. In any such component containing a particle, choose its particle nearest that endpoint $r_0$. Move it from $x_i$ toward $r_0$ through the interval between them. The choice of particle guarantees that its ordering relative to the other particles stays strict throughout. Near $r_0$ its field is
$$
 \frac12\log|x_i-r_0|+R(x_i),
$$
where $R$ extends continuously across $r_0$ because the remaining real root, the denominator zero, and the nonreal roots all differ from $r_0$. All interactions of the moving charge converge to finite values because every fixed particle differs from $r_0$. This proves the unboundedness and the one-particle Nash assertion. The variation preserves the charge count in each interval of the nonsingular line.

## Zero mass and odd degree

An odd-degree polynomial is unchanged by the mass since it vanishes at zero. The short field in odd degree, and in every degree when $\lambda=0$, cancels the two factors of $x$ and gives the following external field, up to an additive constant:
$$
 V_a(x)=\frac{x^4}{2}+\frac12\log(x^2+a),
 \qquad a=\beta_n+\beta_{n+1}.
$$
Here $x p_n=p_{n+1}+\beta_n p_{n-1}$ is the unmodified monic Freud recurrence. The ordinary ladder coefficient and string equation are (2.23) and (2.22) of Ismail's paper, with the squared orthonormal recurrence coefficient equal to $\beta_n$. Therefore $\beta_0=0$, $\beta_j>0$ for $j>0$, and $j=4\beta_j(\beta_{j-1}+\beta_j+\beta_{j+1})$. [Ismail, Pacific J. Math. 193 (2000), pp. 355–369](https://msp.org/pjm/2000/193-2/pjm-v193-n2-p.pdf#page=110)

In degree one, the first string equation gives $a=1/(4\beta_1)>1/2$. Indeed, $\beta_1=m_2/m_0$ for $m_j=\int_\mathbb R x^j e^{-x^4}\,dx$, and strict Cauchy–Schwarz and $m_4=m_0/4$ give $m_2^2<m_0^2/4$. For $n\ge2$, the string equation bounds $\beta_{n+2}\le\sqrt{n+2}/2$. If $a^2\le1/6$, then
$$
 n+1=4\beta_{n+1}(a+\beta_{n+2})
 \le 4a(a+\beta_{n+2})
 \le \frac23+\sqrt{\frac{2(n+2)}3}< n+1.
$$
The last strict inequality follows by squaring $n+1/3>0$, since the difference is $n^2-11/9>0$. Hence $6a^2>1$ in all degrees.

The external field is strictly convex because
$$
 V_a''(x)=6x^2+\frac{a-x^2}{(x^2+a)^2}>0.
$$
Its numerator over the positive common denominator equals
$6x^2((x^2+a)^2-a^2)+(6a^2-1)x^2+a>0$.
For every pair $i<j$, the interaction $-\log(x_j-x_i)$ is convex on the convex set of strictly ordered configurations. Adding the strictly convex field terms produces a strictly convex energy. The published critical-point identity for the zeros then gives the unique global minimizer. It also gives the one-particle Nash property.

## Earlier work

The charge positions and the critical-point identities are published inputs. The 2005 ETNA paper defines stability as global minimization and explicitly sets that question aside while studying a sufficient local Hessian condition. The 2016 extension with a quadratic term in the quartic potential also studies criticality, for example in Eq. (42). The 2020 work on a sextic weight leaves the analogous global question aside, and the 2023 review repeats the quartic stability question. The divergence and the one-particle variation apply to the exact real energy (4.4), including for masses with a positive local Hessian. [Arceo–Huertas–Marcellán, §4](https://arxiv.org/abs/1505.01528) · [2020 sextic model](https://doi.org/10.3390/math8081250) · [2023 review](https://dergipark.org.tr/en/download/article-file/3364839)

## Reproduction

`FreudEnergy.source_classical_min` checks strict global minimality for the actual finite energy under the stated classical recurrence, degree-one bound, ordered zeros, and coordinatewise critical equation as inputs. `FreudEnergy.source_even_energy_unbounded` checks the exact quartic field and particle sum, including preservation of order and a move toward a root on the same side of zero. `FreudEnergy.source_even_no_lower_bound` proves the global consequence without assuming a starting configuration. The parity identification of the ladder coefficient and the orthogonality facts are the cited written inputs above. The degree-two supplement isolates the local question.
