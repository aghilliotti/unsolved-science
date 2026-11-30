# No uniform stopping time in a proper attracting basin

[Fornæss and Sibony, Question 2.14, p. 532](https://ddd.uab.cat/pub/pubmat/pubmat_a2001v45n2/pubmat_a2001v45n2p529.pdf) ask for a bound \(N(\delta)\) such that an orbit segment of length \(N(\delta)+1\) cannot stay in the attracting basin while remaining at distance strictly greater than \(\delta\) from both the basin boundary and its attracting fixed point. Their hypotheses allow a holomorphic automorphism of \(\mathbb C^k\) or a holomorphic endomorphism of \(\mathbb P^k\). The proposed uniform bound fails for a single fixed polynomial automorphism of \(\mathbb C^3\), with the usual Euclidean distance and a proper basin whose boundary is nonempty.

Take
\[
 F(x,y,z)=(x^2+y/8,\ x,\ z/2),\qquad
 F^{-1}(X,Y,Z)=(Y,\ 8(X-Y^2),\ 2Z).
\]
Both maps are polynomial and mutually inverse. The fixed point \(p=(0,0,0)\) is attracting. Indeed, for the first two coordinates put
\[
 H(x,y)=(x^2+y/8,x),\qquad r(x,y)=\max(|x|,|y|/2).
\]
If \(r(x,y)\le1/4\), then
\[
 |x^2+y/8|\le r(x,y)^2+r(x,y)/4\le r(x,y)/2,
 \qquad |x|/2\le r(x,y)/2.
\]
Thus \(r(H(x,y))\le r(x,y)/2\) on that set. The third coordinate independently contracts by \(1/2\).

Let \(\Omega=\{q:F^n(q)\to p\}\). It contains the open cylinder
\[
 \{(x,y,z): r(x,y)<1/4\}.
\]
Any point in \(\Omega\) eventually enters this cylinder and all points entering it converge to \(p\). Therefore \(\Omega\) is the union of its open iterate preimages and is open. The fixed point \((7/8,7/8,0)\) belongs to its complement, so \(\Omega\) is proper. Connectedness of \(\mathbb C^3\) now implies \(\partial\Omega\ne\varnothing\).

Choose \(\delta=1/8\). Every boundary point \((x,y,z)\) has \(r(x,y)\ge1/4\) since the cylinder is open and lies in \(\Omega\). Hence its Euclidean distance to every point on the third coordinate axis is at least \(1/4\). For any integer \(N\ge0\) take \(q_N=(0,0,2^N)\). For \(0\le k\le N\) we have
\[
 F^k(q_N)=(0,0,2^{N-k})\in\Omega,\qquad
 \operatorname{dist}(F^k(q_N),p)\ge1,\qquad
 \operatorname{dist}(F^k(q_N),\partial\Omega)\ge1/4.
\]
Both inequalities in the question are strict relative to the chosen \(\delta\). No finite \(N(\delta)\) works.

The counterexample uses the Hénon form indicated in the question, with an extra contracting coordinate. The underlying two-dimensional attracting Hénon example is classical, for instance [Wiegerinck, §5.5](https://staff.science.uva.nl/j.j.o.o.wiegerinck/edu/scv/scvboek.pdf). The proper basin and its Euclidean clearance allow the additional coordinate to disprove the uniform bound, without adopting a convention for distance to an empty set. The argument leaves the stopping-time estimate for the source's separate two-dimensional Hénon example open.

On compact projective space a finite bound exists for each fixed map and \(\delta>0\). If the basin boundary is nonempty, take the closure of the points satisfying the two distance inequalities. It is compact and lies inside the basin, since its distance from the boundary is at least \(\delta\). A trapping neighborhood of the attracting point inside its \(\delta\)-ball has increasing open preimages covering this compact set. A finite subcover gives a uniform entrance time. If the basin is the whole projective space, the same compact argument applies to the whole space. This existence argument does not give an effective numerical estimate in the projective case.

The Lean certificate models the ordinary Euclidean squared distance by the sum of the three squared complex coordinate norms, with the product topology for the basin and its frontier. It checks polynomial inverse identities, the attracting cylinder, nonempty frontier, and the growing family of exact orbit windows.
