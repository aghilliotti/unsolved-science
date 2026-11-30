# A distortion obstruction for the standard metric Hilbert cube

Hrušák and van Mill's Problem 29 has a negative answer for every weighted maximum metric in Dijkstra's Question 22. For any positive nonincreasing sequence $s_i\to0$, put $Q=[0,1]^{\mathbb N}$ and write
\[
  \rho_s(x,y)=\max_i s_i|x_i-y_i|.
\]
The supremum is a maximum because the summands converge to zero. In these metrics a surjection carrying the origin to a point with an interior coordinate must have an upper-to-lower distortion ratio at least two. [Hrušák–van Mill, §3.7, Problem 29](https://staff.fnwi.uva.nl/j.vanmill/papers/papers2018/HrusakMill_1-2018.pdf), [Dijkstra, pp. 1515–1516, Question 22](https://www.few.vu.nl/~dijkstra/research/papers/2010lipschitz.pdf).

## The obstruction at the origin

Every coordinate of $Q$ is nonnegative so $|u_i-v_i|\le\max(u_i,v_i)$ for every $u,v\in Q$. Thus
\[
  \rho_s(u,v)\le\max(\rho_s(0,u),\rho_s(0,v)).
\]
Let $h:Q\to Q$ be surjective, with constants $0<m\le M$ such that
\[
  m\rho_s(x,y)\le\rho_s(hx,hy)\le M\rho_s(x,y)
\]
for all $x,y\in Q$. Suppose $b=h(0)$ and $0<b_i<1$. Choose $0<t\le\min(b_i,1-b_i)$ and let $b^-,b^+$ agree with $b$ at every coordinate except $i$, where their values are $b_i-t$ and $b_i+t$. Their distances to $b$ are both $r=s_i t>0$, and their mutual distance is $2r$. Choose $u,v\in Q$ with $h(u)=b^-$ and $h(v)=b^+$. The lower bound on $h$ gives $\rho_s(0,u),\rho_s(0,v)\le r/m$. The inequality at the origin and the upper bound on $h$ now give
\[
  2r=\rho_s(b^-,b^+)\le M\rho_s(u,v)\le (M/m)r.
\]
Consequently $M\ge 2m$. The same argument applies at any corner by independently reflecting the coordinates where its value is one.

## Two countable dense sets

Let $B$ consist of the sequences with rational coordinates strictly between zero and one and with every coordinate after some finite prefix equal to $1/2$. Each fixed prefix length gives a countable set, including prefix length zero. Given $x\in Q$ and radius $\eta>0$, first choose $N$ so that $s_i<\eta/2$ for $i\ge N$. Choose interior rational approximations to the first $N$ coordinates with error below $\eta/(2(s_0+1))$ and then set the tail to $1/2$. The distance from $x$ is at most $\eta/2$, so $B$ is dense. The set $A=B\cup\{0\}$ is also countable and dense.

Every homeomorphism with $h[A]=B$ sends the origin to a point of $B$. For the survey's tolerance $\varepsilon=1/4$, an almost isometry would have lower bound $m=3/4$ and upper bound $M=5/4$, in conflict with $M\ge2m$. This proves the stated negative answer. In Dijkstra's logarithmic norm the same calculation gives a lower bound of $(\log 2)/2$ on the norm of any homeomorphism taking the origin into $B$.

Every neighborhood of the origin also contains points with an interior first coordinate, by choosing that coordinate positive and arbitrarily small. The uniform lower bound excludes LSLH for the same metrics, giving the negative answer to the first clause of Dijkstra's Question 22. Its second clause considers other compatible metrics. The isometrically homogeneous option in that clause is ruled out by the Euclidean-manifold theorem of Banakh and Repovš, since the Hilbert cube is locally compact, locally contractible and infinite-dimensional. This proof concerns the weighted maximum metrics. [Banakh–Repovš, Theorem 1.2](https://doi.org/10.1016/j.topol.2010.02.012), [Banakh's application](https://mathoverflow.net/questions/507015/symmetric-metric-on-the-hilbert-cube).

## Earlier results and verification

Dijkstra's Proposition 21 excludes L-homogeneity of these spaces by comparing global eccentricities. The local distortion inequality and the two dense sets above answer the countable dense homogeneity question. Väisälä and Hohti studied ordinary bi-Lipschitz point homogeneity, allowing a finite distortion constant which can be larger than the required near-isometry bound. [Dijkstra, Proposition 21](https://doi.org/10.1216/RMJ-2010-40-5-1505), [Väisälä, 1980](https://doi.org/10.1016/0166-8641(80)90021-8), [Hohti, 1985](https://doi.org/10.1090/S0002-9947-1985-0797046-7).

`CubeDistortion.lean` checks the actual weighted maximum metric, the bound at the origin, the two coordinate perturbations, the numerical distortion contradiction and the construction and density of the two countable sets. From the repository root run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20296/artifacts/*/*.lean`.
