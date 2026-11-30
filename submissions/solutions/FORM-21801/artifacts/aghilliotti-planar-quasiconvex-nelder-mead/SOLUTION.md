# Planar Nelder–Mead vertex values for quasiconvex objectives

Galántai's Section 7 asks how far the convexity hypotheses in the planar convergence results can be relaxed. They can be replaced by quasiconvexity and upper semicontinuity. In fact, lower semicontinuity alone does not suffice. [Galántai, Algorithms 1 and 2, Theorems 3 and 4, and Section 7](https://doi.org/10.3390/a17110523)

Galántai's earlier paper gives convergence of the individual ordered values and analyzes shrinking under quasiconvexity in Lemmas 6–7. Section 7 of the source reports equality of the top two limits for bounded-below planar quasiconvex objectives. The source's Theorem 3 uses the finite order of planar reflections in the convex case. The proof below extends that reasoning to upper-semicontinuous quasiconvex objectives by controlling late contractions with convex sublevel sets. [Galántai, *Convergence of the Nelder–Mead Method for Convex Functions*, Acta Polytechnica Hungarica 21(10), 185–203 (2024)](https://acta.uni-obuda.hu/Galantai_150.pdf)

**Theorem.** Let \(f:\mathbb R^2\to\mathbb R\) be bounded below, upper semicontinuous and quasiconvex. Start either of Galántai's two Nelder–Mead algorithms from a nondegenerate triangle, using the coefficients and decision inequalities in Section 2. The three ordered vertex function values converge to the same finite limit. The result applies to every allowed tie choice of the original algorithm.

## A gap in the limits forces a fixed low set

Write \(f_{1,k}\le f_{2,k}\le f_{3,k}\) for the ordered values at step \(k\), including for the algorithm that does not maintain that ordering internally. In both algorithms a non-shrink step strictly improves the replaced worst value. In a shrink, each vertex moves to its midpoint with a best vertex. By quasiconvexity its value cannot increase. Consequently all three ordered sequences are nonincreasing and bounded below. Let their limits be \(L_1\le L_2\le L_3=P\).

Suppose some limit is less than \(P\). There are \(m\in\{1,2\}\) such low limits. For all sufficiently late iterations exactly \(m\) vertices have values less than \(P\), and those values are at most a fixed \(A<P\). The other vertices have values at least \(P\). Every non-shrink step replaces a high vertex and the accepted replacement must still have value at least \(P\), since otherwise there would be \(m+1\) low values. In particular the expansion branch is impossible, because it accepts a point better than the current best. At a shrink the lower vertices remain lower by quasiconvexity, and the fixed count implies that the higher vertices remain higher. The lower vertices stay in the convex hull of the lower vertices at the start of this tail, since a shrink is centered at a best vertex. That hull is compact and lies in \(\{f\le A\}\).

## Shrinks eventually cease

For vertices \(p_1,p_2,p_3\), let \(E=\sum_{i<j}\|p_i-p_j\|^2\). If \(w\) is the worst vertex, let \(a,b\) be the other vertices and \(c=(a+b)/2\). A reflection or either contraction replaces \(w\) by \(w'=c+\alpha(w-c)\), with \(\alpha=-1,-1/2,1/2\), respectively. The identity
\[
\|w-a\|^2+\|w-b\|^2=2\|w-c\|^2+\|a-b\|^2/2
\]
shows that these updates do not increase \(E\). A shrink divides \(E\) by four. Thus the diameter is bounded on the tail. If shrinks occurred infinitely often, the diameter would tend to zero. Take a convergent subsequence of one lower vertex in the compact hull above. The upper vertices on the same subsequence converge to its limit \(z\), where \(f(z)\le A<P\). Upper semicontinuity then contradicts their values being at least \(P\). Hence there are only finitely many shrinks.

## Contractions eventually cease

After the last shrink the lower vertices are fixed. Choose one, denoted \(a\). All vertices are bounded because \(a\) is fixed and the diameter is bounded. For each sufficiently late accepted contraction the trial center \(z_k\) has the form
\[
z_k=\tfrac14 a+\tfrac14 b_k+\tfrac12 q_k,
\]
where \(b_k\) is the other vertex retained in the step. For an inside contraction \(q_k\) is the worst vertex. For an outside contraction \(q_k\) is the reflected point, whose value is strictly below the worst value by the branch condition. Therefore for each \(\varepsilon>0\), both \(f(b_k)\) and \(f(q_k)\) are at most \(P+\varepsilon\) for all sufficiently late such contractions.

Upper semicontinuity at \(a\) gives a ball \(B(a,\rho)\subseteq\{f\le P\}\) for some \(\rho>0\). The sublevel sets are convex, so
\[
B(z_k,\rho/4)\subseteq\{f\le P+\varepsilon\}
\]
for each \(\varepsilon>0\) and all sufficiently late centers. Suppose infinitely many of these centers have \(f(z_k)>P\). The offending centers are bounded since the vertices and their reflected points are bounded, so a subsequence converges to some \(z\). For each \(\varepsilon>0\), once the center is within \(\rho/8\) of \(z\) its ball contains \(B(z,\rho/8)\). It follows that \(B(z,\rho/8)\) is contained in all the sublevel sets \(\{f\le P+\varepsilon\}\), hence in \(\{f\le P\}\). This contradicts the offending centers converging to \(z\). Thus every sufficiently late accepted contraction has value at most \(P\).

Such an accepted contraction must have value \(P\), since it replaces a high vertex and cannot add another low vertex. It strictly improves the old worst value, so it reduces the number of vertices whose values exceed \(P\). No non-shrink step can increase that number. There can therefore be only finitely many contractions.

## Reflections cannot continue forever

The finite reflection argument is the planar involution used in the source's proof of Theorem 3. The slot formulation below also handles the original algorithm's allowed tie choices. [Galántai, Theorem 3](https://doi.org/10.3390/a17110523)

If there are two lower vertices, an ordinary reflection must have value less than the second-best value, which is below \(P\). Such a replacement is impossible.

If there is one lower vertex, take it as the fixed origin and denote the other two vertices by \(u,v\), tracked by their slots. Reflecting \(v\) updates \((u,v)\) to \((u,u-v)\), and reflecting \(u\) updates it to \((v-u,v)\). These two maps are involutions, and their product sends \((u,v)\) to \((v-u,-u)\) and has order three. Any word in them reduces to one of at most six maps. Thus the triangle has only finitely many possible configurations during this reflection-only tail. Yet each reflection strictly decreases the sum of the vertex function values. This is a contradiction, and proves equality of the limits.

## Lower semicontinuity alone

Set \(f(0,0)=0\) and \(f(x,y)=1\) at every other point. This function is bounded below, lower semicontinuous and quasiconvex. Start from the origin and the two coordinate unit vectors. For either choice of worst nonzero vertex, the reflection and inside contraction are both nonzero and have value 1, so both algorithms shrink. The same argument holds after every shrink. The triangles are nondegenerate and the ordered values stay \((0,1,1)\).

The attached exact rational script checks the six reflection maps and the branch decisions for the discontinuous example. The convergence theorem uses the argument above for arbitrary upper-semicontinuous quasiconvex objectives.
