# Exact maximum concurrence in a tangential polygon

Let $D$ consist of the lines containing the diagonals of a convex $n$-gon circumscribed about a circle and the lines joining contact points of nonadjacent sides. Count distinct lines through one finite point. The largest possible count is
$$
M(n)=
\begin{cases}
n&\text{if }n\text{ is even},\\
n-2&\text{if }n\text{ is odd},
\end{cases}
\qquad n\ge4.
$$
This answers the fixed-$n$ maximum question in Smarandache’s Open Problem 2.2. The same numerical maximum applies to every nondegenerate ellipse by the affine equivalence already established in PR #715. [Eight Solved and Eight Open Problems, p. 2](https://fs.unm.edu/EightOpenProblemsGeometry.pdf) · [Nine-problem version, p. 2](https://arxiv.org/pdf/1003.2153v4#page=2) · [Ellipse reduction](https://github.com/Okidoki9903/unsolved-science/pull/715)

## Cases that reduce to pairing

The usual circumscription convention also gives convexity if we begin with a simple polygon containing the disk and touching every side in its relative interior. Orient the boundary with the disk to the left. At an outgoing vertex, the signed distance along the current tangent from its contact to the vertex is positive. For a unit circle this distance is $\tan(\delta/2)$, where $\delta\in(0,2\pi)$ is the counterclockwise gap from the current contact normal to the next. Indeed the current contact may be placed at $(1,0)$ and the vertex then has coordinates $(1,(1-\cos\delta)/\sin\delta)$. Parallel adjacent tangents cannot meet, and coincident tangents would have overlapping side interiors at the contact, so every gap is strictly between $0$ and $\pi$. All boundary turns are therefore strictly convex.

Every contact lies in the relative interior of its side. A diagonal line meets the boundary only in its two vertex endpoints, so the diagonal and contact-chord families are disjoint. A line contains at most two sites of either family, because the polygon vertices are extreme and the contacts lie on a circle.

When the concurrency point $P$ is neither a vertex nor a contact, lines through it in either family use disjoint pairs of sites within that family. Indeed, two lines sharing one site different from $P$ are identical. Thus each family has at most $\lfloor n/2\rfloor$ lines through $P$. This alone bounds the total by $n$ for even $n$.

There are several cases at or outside the circle.

- **Inside the polygon and outside the incircle.** Normalize the incircle to radius one. The nearer endpoint $a$ of a secant from $P$ satisfies $a\cdot P>1$. For instance, along the ray from $P$ entering the circle at $a$, the derivative of squared radius at entry is $2a\cdot(a-P)<0$. But every selected contact satisfies $a\cdot P\le1$ because its tangent supports the polygon. Hence there are no contact chords here. If $P$ is a vertex, its diagonal count is $n-3$. Otherwise its diagonal count is at most $\lfloor n/2\rfloor$.
- **On the incircle.** A secant through $P$ already has $P$ as one of its two circle points. Hence there are no contact chords unless $P$ is a contact; at a contact there are exactly $n-3$ allowed contact chords and no diagonals. The bounds are again $n-3$ or $\lfloor n/2\rfloor$.
- **Outside the polygon.** There are two distinct supporting lines from $P$ to the polygon. Each contains a vertex, and neither contains a diagonal. Choose one vertex on each. These two vertices are distinct and unavailable for diagonal pairings through $P$. Thus the total is at most $\lfloor(n-2)/2\rfloor+\lfloor n/2\rfloor$.

For $n=2m+1\ge5$, all these bounds are at most $2m-1$.

## The odd interior case

It remains to rule out $m$ diagonal lines and $m$ contact chords for $n=2m+1$ when $P$ is strictly inside the incircle. Rotate and rescale so that the incircle is the unit circle and $P=(p,0)$ with $0\le p<1$. In homogeneous coordinates use
$$
[X:Y:Z]\longmapsto [X-pZ:sY:Z-pX],
\qquad s=\sqrt{1-p^2}.
$$
The inverse is obtained by replacing $p$ by $-p$, up to the nonzero scalar $1-p^2$. The transformation scales the conic’s bilinear form $XX'+YY'-ZZ'$ by $1-p^2$. It therefore preserves the circle and maps each tangent to the tangent at the corresponding point. It sends $P$ to the center. Its denominator is positive on the closed unit disk, so its restriction to the circle is a homeomorphism and preserves cyclic adjacency. The Lean file checks the two algebraic identities used here.

The $m$ contact chords, after transformation, join antipodes. They consume $2m$ contacts, leaving one additional contact. In the centrally symmetric set of $2m$ contacts, every successive angular gap is shorter than a half-turn. Otherwise the points would lie in a closed semicircle, which can contain the two endpoints of only one antipodal pair. Adding one contact retains this strict bound. Thus all adjacent tangent intersections in the transformed configuration are finite. Since intersecting tangent lines are mapped to intersecting tangent lines, these are exactly the transformed polygon vertices.

The tangent intersection for any adjacent contacts lies on the ray through the midpoint of their angular gap. More explicitly, if its gap has width $w$ and midpoint direction $\theta$, it is $u_\theta/\cos(w/2)$, where $u_\theta$ is the unit vector at angle $\theta$. The angular gap bound makes the scalar positive, and the formula follows by taking its dot product with the two contact directions. Its dot product with any contact outside that gap is strictly less than one, since that contact is farther from $\theta$ on the circle. Thus the vertices lie strictly on their own gap rays.

Before adding the unpaired contact, the $2m$ gaps had $m$ antipodal pairs of midpoint rays. Rotate angles so that the split gap is $(0,w)$, using one unit for a half-turn. If the new contact is at $t$ with $0<t<w<1$, the midpoint ray $w/2$ is replaced by $t/2$ and $(t+w)/2$. The opposite gap retains its only ray $1+w/2$. None of these three rays can pair with another vertex ray. Each of the two new rays would need its opposite in $(1,1+w)$, where $1+w/2$ is the only ray. That opposite would require the original midpoint, which was removed. The Lean lemma odd_split_pair_bound verifies that all vertex pairs exclude these three sites and that the remaining site count bounds their number by $m-1$. This rules out the supposed total $2m$.

## Attainment and equality

For even $n=2m$, take any $2m$ distinct centrally symmetric contacts. The corresponding circumscribed polygon is defined by their tangents. The gap bound established above ensures it is bounded. Opposite contacts are nonadjacent, and its opposite tangent intersections are nonadjacent vertices. Their two disjoint line families give $m+m=n$ lines through the center.

For odd $n=2m+1$, start from those $2m$ contacts and insert a single additional contact strictly inside one gap. The $m$ original opposite contact pairs remain nonadjacent. Exactly $m-1$ old opposite vertex pairs survive, all still nonadjacent. This gives $m+(m-1)=n-2$ lines through the center.

In particular, for an even polygon equality occurs exactly when the concurrence point is inside the incircle and the projective map taking it to the center makes the contact set centrally symmetric. The other cases are strictly below $n$. For odd order, the central construction gives an attaining family at every order. More generally, the pairing proof gives the following equality test at a prescribed point. On or within the polygon but outside the open incircle there is no odd equality. Outside the polygon, equality requires $m$ contact pairs and $m-1$ diagonal pairs through the point. Inside the incircle, the full set of $m$ contact pairs always gives equality, and otherwise equality requires $m-1$ contact pairs and $m$ diagonal pairs. These pairing tests concern nonadjacent sites.

## Independent reproduction

The rational witness uses contact directions
$$
u(q)=\left(\frac{1-q^2}{1+q^2},\frac{2q}{1+q^2}\right)
$$
for $q=0,1,\ldots,m-1$, together with their antipodes. These directions follow the upper semicircle in increasing order. For odd order it inserts $u(1/2)$ between $u(0)$ and $u(1)$. The program verify.py accepts any requested integer $n\ge4$. It intersects adjacent tangents over the rationals, verifies every support inequality, enumerates both line sets, and checks exact concurrence counts. The default runs all orders 4 through 64.

Concurrence.lean checks the projective bilinear-form and inverse identities, the general disjoint-pair cardinality bound, and the exclusion and count after splitting the angular gap. The standard convex-polygon bridge from these identities and finite pairing conditions to the geometric incidence statement is proved above.
