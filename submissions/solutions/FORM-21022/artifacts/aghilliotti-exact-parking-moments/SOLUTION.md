# Exact higher moments of parking-function counts on random trees and mappings

Srakar's Section 3 item (7) asks for higher moments of the number of length-\(n\) parking functions of a random rooted labelled tree. The cited original question is Lackner and Panholzer's Section 5 item (2), which uses a uniformly random mapping \([n]\to[n]\). We give exact formulas for every raw moment in both models and a polynomial-time integer recurrence in \(n\) for each fixed moment order. The claims concern finite-\(n\) moments and the finite probability distributions they determine. [Srakar, Section 3 item (7)](https://arxiv.org/abs/2505.15826v1) [Lackner–Panholzer, Section 5 item (2)](https://marielouise.lackner.xyz/mappingparking_preprint.pdf)

## One fully parked tree, several driver classes

Fix a moment order \(d\ge1\). For a single host tree or mapping, its parking-function count raised to the \(d\)-th power counts \(d\) independently ordered preference lists, each parked separately in that same host. Call them classes. In a rooted tree, drivers travel toward the root. If a vertex has \(c_i\) initial drivers in class \(i\), the number that reaches it is \(c_i\) plus the sum of arrivals forwarded from its children. At most one parks there, and the remainder is forwarded. This conservation argument applies independently of the processing order.

When \(n\) drivers park successfully on \(n\) vertices, every vertex is occupied. A subtree can receive no drivers from outside, so every child subtree must itself be fully occupied by drivers starting inside it. Its overflow is its driver count minus its vertex count.

Use an exponential generating function \(F(z,\mathbf y)\) for rooted labelled trees fully occupied in every class, with \(z\) marking vertices and \(y_i\) marking the \(i\)-th overflow. A local vector of driver counts \((c_i)\) has weight \(\prod_i1/c_i!\). Multiplication by the final class factorials restores all orders of the preference lists. At the root the children are an unordered set of such trees, and \(\exp(\sum_i y_i)\) supplies the root preferences. Each class must have at least one arrival, and one driver then parks in each class. Thus
\[
F(z,\mathbf y)=\frac{z}{\prod_i y_i}
 \left(\prod_{i=1}^{d}(1-E_i)\right)
 \exp\left(\sum_i y_i+F(z,\mathbf y)\right),
\qquad E_i U=U\big|_{y_i=0}.
\tag{1}
\]
Here the operators delete terms of zero arrival in the corresponding classes. Division shifts each remaining arrival count down by one. The equation recursively determines all coefficients in \(z\) because its right side contains a factor \(z\). For \(X_n^{\rm tree}\), the count under a uniform rooted labelled tree, zero root overflow in all classes gives
\[
\mathbb E\big[(X_n^{\rm tree})^d\big]
= \frac{(n!)^{d+1}}{n^{n-1}}\,[z^n\mathbf y^{\mathbf0}]F.
\tag{2}
\]
The denominator uses Cayley's count of rooted labelled trees.

## Mapping components and the zero-net condition

A functional digraph is an unordered set of components, each a directed cycle of vertices with rooted trees attached and oriented into it. A full parking configuration again fills every vertex. Only drivers starting in an attached subtree can park there, so each attached tree must be fully occupied. After those trees have used one space per vertex, their overflows, together with the drivers initially choosing cycle vertices, enter the cycle. A cycle of length \(\ell\) can accommodate exactly \(\ell\) drivers when it is full. Any arrival at the cycle can find every cycle vertex by following its successor map. Hence \(\ell\) total arrivals on the cycle guarantee success independent of their order. Fewer leave unused spots, and more force failure. With \(n\) drivers and \(n\) spaces, a global success must fill each component, and there is no transfer between components.

A cycle vertex has the decoration series
\[
V(z,\mathbf y)=\frac{z}{\prod_i y_i}
 \exp\left(\sum_i y_i+F(z,\mathbf y)\right).
\tag{3}
\]
There is no local positive-arrival restriction at a cycle vertex: it can be filled by a driver entering at another cycle vertex. The exponent of \(y_i\) in (3) is arrivals there minus one space, so it may be \(-1\). Requiring zero total exponent separately for each class around each cycle enforces exactly \(\ell\) arrivals. Using labelled cycles and sets gives
\[
C(z)=\operatorname{CT}_{\mathbf y}\sum_{\ell\ge1}\frac{V(z,\mathbf y)^\ell}{\ell},
\qquad M(z)=\exp C(z),
\qquad
\mathbb E\big[(X_n^{\rm map})^d\big]=\frac{(n!)^{d+1}}{n^n}\,[z^n]M(z).
\tag{4}
\]
The factor \(1/\ell\) identifies rotations of the ordered cycle vertices. It also covers loops at \(\ell=1\). It is important that the constant term in (4) is imposed before forming the set of components.

For \(d=1\), Lackner and Panholzer's Theorems 3.1 and 3.4 already show that the total parking-function count over mappings is \(n\) times the total over rooted trees. Equivalently, the two first moments agree after division by their respective host counts. The second moments below show where the two host distributions begin to differ. [Lackner–Panholzer, Sections 3.1 and 3.3](https://marielouise.lackner.xyz/mappingparking_preprint.pdf)

## Integer recurrence and complexity

For a cutoff \(N\), keep only trees or forests with \(s\le N\) vertices and at most \(N\) drivers in each class. Counts in the following recurrences use ordered preference lists and a fixed set of \(s\) distinct vertex labels. Let \(T_{s,\mathbf r}\) count fully parked trees of size \(s\) and overflow vector \(\mathbf r\), and \(B_{s,\mathbf r}\) count unordered forests of such trees with total overflow vector \(\mathbf r\). Store only \(0\le r_i\le N-s\). Set \(B_{0,\mathbf0}=1\) and the other empty-forest counts to zero.

For a root, choosing its label and interleaving the root preferences with the remaining list gives
\[
T_{s,\mathbf r}=
 s\sum_{\mathbf f\le \mathbf r+\mathbf1}
 B_{s-1,\mathbf f}\prod_{i=1}^{d}\binom{s+r_i}{r_i+1-f_i}.
\tag{5}
\]
Indeed the root has exactly \(r_i+1-f_i\) initially assigned drivers. To decompose a nonempty forest, take the component containing its smallest label:
\[
B_{s,\mathbf r}=
\sum_{a=1}^s \binom{s-1}{a-1}
 \sum_{\mathbf u\le\mathbf r}
 T_{a,\mathbf u}B_{s-a,\mathbf r-\mathbf u}
 \prod_{i=1}^{d}\binom{s+r_i}{a+u_i}.
\tag{6}
\]
All vector indices are nonnegative and the inequalities are componentwise. In a size step, compute (5) before (6).

For mappings, count one decorated cycle vertex of size \(s\) by its actual preference counts \(\mathbf m\), keeping \(0\le m_i\le N\). Its attached forest has \(s-1\) vertices. If the forest has overflow \(\mathbf f\), interleave its \(s-1+f_i\) preferences with the remaining root preferences in each class, and choose any of the \(s\) root labels. This constructs all decoration counts \(V_{s,\mathbf m}\) from \(B\). Then compute ordered sequences of \(\ell\) decorations by splitting off the first decoration. Its size \(a\) and preference counts \(\mathbf u\) contribute the interleaving factor
\(\binom{s}{a}\prod_i\binom{m_i}{u_i}\).
Keep only total counts \(m_i\le N\). At each \((s,\ell)\), keep the entry \(\mathbf m=(s,\ldots,s)\) for the successful cycle and divide it by \(\ell\); sum over lengths to give \(C_s\), the integer connected mapping total. The division is exact because the \(\ell\) rotations of any cycle with distinct vertex labels are different ordered sequences.

Finally let \(M_0=1\) and use the smallest vertex label to designate a component of a mapping of size \(s\). The mapping total is
\[
M_s=\sum_{a=1}^s \binom{s-1}{a-1}\binom{s}{a}^{d} C_a M_{s-a}.
\tag{7}
\]
Every component with \(a\) vertices has \(a\) preferences in every class by the zero-net condition. Dividing \(T_{n,\mathbf0}\) by \(n^{n-1}\) or \(M_n\) by \(n^n\) gives (2) or (4).

For fixed \(d\), the tree/forest tables have \(O(N^{d+1})\) entries and take \(O_d(N^{2d+2})\) integer arithmetic operations. The decoration-sequence recurrence has at most \(O(N^{d+2})\) states across all lengths and uses \(O_d(N^{2d+3})\) operations. Only two consecutive sequence lengths are needed, so the storage remains \(O_d(N^{d+1})\) integers. Each state counts at most choices of vertices, rooted-forest or mapping structures, and \(d\) lists of at most \(N\) drivers, giving \(O_d(N\log(N+1))\) bits per integer. Binomial coefficients of order at most \(N\) can be tabulated once. This yields polynomial bit complexity at fixed \(d\) and avoids the enumeration of \(n^{n-1}\) host trees or \(n^n\) host mappings. For fixed \(n\), the sequence of moments determines the finite distribution since the counts are integers between 0 and \(n^n\). For example, exact probabilities follow by taking the expectations of the Lagrange interpolation polynomials for that integer interval.

## Independent exact check

The checker directly enumerates all rooted labelled trees via Prüfer codes and all labelled mappings by their successor lists through order four. It simulates the drivers in their listed order, independently of the overflow representation, and compares the first three moments with the recurrences. It also checks the published first-moment identity through order five. Its independently reproduced second moments are

| \(n\) | Rooted tree | Mapping |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 9 | \(19/2\) |
| 3 | \(656/3\) | \(2182/9\) |
| 4 | \(83253/8\) | \(386013/32\) |

Run python3 verify.py for these checks, python3 verify.py N D for the \(D\)-th tree moment at order \(N\), and add --mappings for the corresponding mapping moment.
