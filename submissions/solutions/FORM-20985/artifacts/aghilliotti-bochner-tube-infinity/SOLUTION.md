# A Bochner tube at infinity with an infinitely sheeted envelope

Both assertions in Hazra's Open Question 2.3 are false. There is an open connected \(D\subset\mathbb C^3\) with a ball as its tube type such that a point in \(\mathbb C^3\) has infinitely many distinct preimages in its envelope. The question permits \(n\ge 2\), and the example has \(n=3\).

## The existing seed

Use the bounded domain in Hazra and Porten's *Truncated tube domains with multi-sheeted envelope*, Theorem 1.1, proof Step 3. Their proof supplies a complex linear functional \(L\), a holomorphic branch \(f\) of \(\log L\) on the bounded domain, and a sequence of points of its envelope over one common projected point at which the extension of \(f\) takes pairwise distinct values. Their lifted curve over the circle acquires one fixed signed \(2\pi i\) increment of its logarithm per turn. Choose a point in the seed and apply an invertible complex affine map whose first coordinate is \(L\) divided by its nonzero value at that point, and whose second coordinate vanishes there. Subtract a constant logarithm of the same divisor from the branch. Denote the resulting domain by \(\Omega\subset\mathbb C^2\), its logarithm by \(f\), and the points of its envelope by \(a_j\), with common projection \(a\). We have \(e^f=z_1\) on \(\Omega\), pairwise distinct \(\widehat f(a_j)\), and \(q=(1,0)\in\Omega\). [Hazra–Porten, Theorem 1.1 and Lemma 2.3](https://arxiv.org/abs/2306.00441)

## The tube and the connection

Let \(\Delta=\{w\in\mathbb C:|w|<1\}\). Choose an open Euclidean ball \(P\) centered at \(q\) whose closure lies in \(\Omega\cap\{\Re z_1>0\}\). On \(P\), \(f\) differs from the principal logarithm of \(z_1\) by \(2\pi i k\) for one fixed \(k\in\mathbb Z\). Write \(h(z)=\operatorname{Log}z_1+2\pi i k\) on \(\Re z_1>0\).

In \(\mathbb R^3\) let \(G\) be the ball of radius \(1/4\) centered at \((1,0,4)\). Set
\[
T=G+i\mathbb R^3,\qquad
R=\{w:-1/4<\Re w<17/4,\ |\Im w|<1/4\},\qquad
C=P\times R,\qquad
D=T\cup C\cup(\Omega\times\Delta).
\]
The three sets are open and connected. \(C\) meets \(\Omega\times\Delta\) at \((q,0)\) and meets \(T\) at \((q,4)\). \(T\) is disjoint from the product since \(\Re w>15/4>1\) on \(T\). If \(B\) bounds the squared norm of the imaginary coordinates on \(\Omega\), the imaginary part of \(w\) has modulus less than \(1\) in both other sets. Thus \(r=\sqrt{B+1}>0\) gives \(D\cap\{\|\Im(z,w)\|>r\}=T\cap\{\|\Im(z,w)\|>r\}\). The boundary of \(G\) is the connected positive-radius sphere in \(\mathbb R^3\). It is smooth by the implicit function theorem, since the gradient of squared Euclidean distance from its center is nonzero there. Thus \(D\) has the exact geometry required by Definition 2.2 and Open Question 2.3. On \(T\cup C\) use the branch \(h\) and on \(\Omega\times\Delta\) use \(f\), both independent of \(w\). They agree on the common open set \(P\times(R\cap\Delta)\), giving \(F\in\mathcal O(D)\).

## The extension and its sheets

Write \(E_\Omega=\mathcal E(\Omega)\) and \(E_D=\mathcal E(D)\), with projections \(\pi_\Omega,\pi_D\) and canonical embeddings \(\iota_\Omega,\iota_D\). The Cartan–Thullen and Oka theorem makes \(E_D\) a Stein manifold. The holomorphic map \(z\mapsto\iota_D(z,0)\) on \(\Omega\) therefore extends to a holomorphic map \(\Phi:E_\Omega\to E_D\) by Nemirovskii and Shafikov's map extension lemma. In detail, their lemma uses the Remmert–Bishop–Narasimhan proper embedding of the Stein target \(E_D\) in a finite-dimensional complex coordinate space. All coordinate functions of the slice map extend by the scalar envelope property. The inverse image of the closed complex submanifold representing the target under the extended coordinate map is a closed analytic subset of \(E_\Omega\) containing the canonical open copy of \(\Omega\). Since \(E_\Omega\) is connected, that inverse image is all of \(E_\Omega\). [Nemirovskii–Shafikov, §2.2, Lemma 2.1](https://math.sci.uwo.ca/~shafikov/papers/izvest-8.pdf)

The maps \(\pi_D\circ\Phi\) and \(x\mapsto(\pi_\Omega(x),0)\) agree on \(\iota_\Omega(\Omega)\) and therefore agree on \(E_\Omega\). If \(\widehat F\) is the holomorphic extension of \(F\) to \(E_D\), then \(\widehat F\circ\Phi=\widehat f\) by the same identity theorem, since both restrict to \(f\) on the slice. Thus all \(\Phi(a_j)\) project to \((a,0)\), and the values \(\widehat F(\Phi(a_j))=\widehat f(a_j)\) are pairwise distinct. One fiber of \(\pi_D\) is infinite, answering both parts of the question.

## Scope and prior work

The infinite-sheeted bounded seed and the logarithm distinguishing its sheets are due to Hazra and Porten. The construction above inserts the seed into a domain that agrees with a genuine ball-based tube at large imaginary norm and preserves its sheets. The source already records the positive answer for pure Bochner tubes. The smoothness condition here is on the tube-type boundary \(\partial G\), as stated in the question. [Hazra, Open Question 2.3](https://doi.org/10.1515/conop-2025-0014)

Hazra’s 2026 doctoral thesis, Question 6.1.3, asks the same thing for a tube type equal to a ball centered at zero. A real translation of \(D\) by the negative of the center of \(G\), followed by positive real scaling, gives that form for any prescribed radius \(s>0\). These affine biholomorphisms preserve the separated lifts and the agreement with the tube outside some bound on imaginary norm. [Hazra, thesis §6.1.2](https://miun.diva-portal.org/smash/record.jsf?pid=diva2%3A2049697)

## Reproduction

The written proof is primary. The auxiliary `TubeGeometry.lean` uses actual complex and real Euclidean coordinates. Its `graft_from_normalized_seed` proves the exact norm-cutoff equality, positivity of the cutoff, openness, connectedness, inclusion of the zero slice, and existence of a holomorphic function in the form `AnalyticOnNhd` agreeing with the seed logarithm. `tube_type_boundary` checks the sphere identity, connectedness, and compact closure. `transfer_infinite_fiber` checks the infinite-fiber inference from a map preserving the projection and the distinguishing values. The external envelope of holomorphy results are Hazra–Porten's infinite-sheeted seed and Nemirovskii–Shafikov's map-extension lemma for a Stein target. The proof applies both results in the preceding sections. From the repository root, run `python tools/lean_check.py --require-compile submissions/solutions/FORM-20985/artifacts/aghilliotti-bochner-tube-infinity/TubeGeometry.lean`.
