# The two-color centerpole number of the free group is four

The answer to Banakh's Problem 11.5 is four. We give an explicit four-element centerpole set and show that any three proposed centers admit a two-coloring avoiding every infinite monochromatic symmetric subset about those centers. [Banakh, §11, Problem 11.5](https://arxiv.org/pdf/1111.1015v1#page=16)

For a center `c` in the free group `F` of rank two, write `s_c(x) = c x⁻¹ c`. This involution has one fixed point, since `s_c(x) = x` gives `(c⁻¹x)² = 1` and `F` is torsion-free. For a coloring, the set of `x` with the same color as `s_c(x)` is invariant under `s_c`. If it is infinite then one of its two color classes is infinite and invariant. Conversely an infinite monochromatic invariant set supplies infinitely many such pairs. Here infinite sets are precisely the sets of asymptotic dimension at least zero in the source's convention. For finitely many centers, avoidance is therefore equivalent to having only finitely many vertices incident to monochromatic reflection edges, with the finitely many fixed points immaterial.

## Four centers suffice

Fix a free basis `a,b` of `F` and take the centers `1,a,b,ab`. Composition is from right to left. Set `T_g = s_g s_1`, so that `T_g(x) = gxg`. The even word `T_a T_b T_ab⁻¹` is right multiplication by

```text
c = b⁻¹a⁻¹ba.
```

Conjugating right multiplication by `c` by `s_1` gives left multiplication by `c⁻¹`, so left multiplication by `c` likewise has an even reflection word. Conjugating it by `T_a` gives left multiplication by `d = aca⁻¹`. The words `c = b⁻¹a⁻¹ba` and `d = ab⁻¹a⁻¹b` are cyclically reduced.

Suppose a two-coloring has only finitely many vertices whose reflection at one of the four centers has the same color. Put those vertices in a finite ball of the ambient word metric. For a large positive integer `N`, use the following sequence of even moves:

1. Apply left multiplication by `d` exactly `N` times, from `c^N` to `d^N c^N`.
2. Apply right multiplication by `c⁻¹` exactly `2N` times, ending at `d^N c^(-N)`.
3. Apply left multiplication by `d⁻¹` exactly `N` times, ending at `c^(-N)`.

The move endpoints are words `d^i c^j` with `i >= 0` and `i + |j| >= N`. Their reduced lengths are at least `4(i + |j|) - 2`. At the join, if `i > 0` and `j > 0`, the last `b` of `d^i` cancels the first `b⁻¹` of `c^j`, leaving two consecutive copies of `a⁻¹` and no further cancellation. For `j < 0` the join has no cancellation, since `c⁻¹` starts with `a⁻¹`. The cases `i=0` or `j=0` are cyclically reduced powers. Thus the lengths of all move endpoints tend uniformly to infinity with `N`. Each move expands to a fixed even reflection word. An individual reflection changes ambient word length by at most twice the length of its center, by the triangle inequality and involutivity. Thus all intermediate vertices of the expanded sequence also lie outside the finite ball for large enough `N`. Each reflection then flips color. The even sequence makes `c^N` and `c^(-N)` have the same color, while `s_1` interchanges them and flips color. This contradiction proves the four-center upper bound. The source derives the upper bound from Gryshko and Khelif. [Gryshko and Khelif, JCTA 112 (2005)](https://doi.org/10.1016/j.jcta.2005.02.002)

## At most three centers can be avoided

Left multiplication by a fixed element sends reflection pairs about `c` to reflection pairs about its left translate. Normalize a set of three distinct centers to `1,u,v`. A smaller set can be enlarged to three before applying the argument. Equivalently, the cyclic case below includes the single-center case with `u=v=1`.

Make the simple reflection graph on `F` in which `x` and `s_c(x)` are adjacent if distinct, for the three centers. If a finite deletion makes it bipartite, properly two-color the remaining graph and extend the coloring arbitrarily to the deleted vertices. All monochromatic edges then meet the deleted vertices. There are finitely many such edges, since each vertex has degree at most three.

### Commuting centers

If `u,v` commute and are not both trivial, they belong to a common infinite cyclic subgroup `<h>`. This follows from the cyclic-centralizer property in free groups, obtained by restricting the centralizer to translations of a nontrivial element's axis in the Cayley tree. The subgroup and its complement are both invariant under the three reflections. On the complement there is no odd closed walk. Indeed any odd word in reflections about powers of `h` is a reflection about a power of `h`, since the product of three reflections about `h^i,h^j,h^k` is the reflection about `h^(i-j+k)`. The fixed point of such an odd word lies in `<h>`. Two-color this complement by bipartiteness. On `<h>` color by whether the exponent is nonnegative or negative. Reflections about `h^i` send `h^j` to `h^(2i-j)`, so only finitely many exponents give same-color pairs. When both normalized centers are trivial, inversion pairs each nonidentity element with a distinct inverse and these pairs can be colored oppositely.

### Noncommuting centers

Let `H = <u,v>`. By Nielsen–Schreier, this two-generated nonabelian subgroup is free of rank two. The natural map from a free group of rank two onto it is an isomorphism by Hopficity of finitely generated free groups. Thus `u,v` form a free basis of `H`. Let `φ` be the automorphism of `H` sending each of `u,v` to its inverse. The abstract group

```text
Γ = H ⋊ <t>,   t² = 1,   t h t = φ(h)
```

is the free product of three copies of the group of order two, on generators `t,ut,vt`. This follows directly from the presentation: substitute `u=(ut)t, v=(vt)t` into the relations, leaving precisely the three square relations. The following action on `F` has these three generators acting as the three reflections:

```text
h · x = h x φ(h)⁻¹,   t · x = x⁻¹.
```

Indeed the formula for `h` is a group action, and conjugation by inversion replaces `h` by `φ(h)`. In particular `ut` acts as `s_u` and `vt` as `s_v`.

Let `T` be the ambient Cayley tree of `F` and let `Y` be the minimal `H`-invariant subtree. It is the convex hull of the axes of nontrivial elements of `H`. The quotient `H\Y` is a finite connected core graph of rank two. For finiteness one can start with the union of the two finite path segments from the identity to the basis generators of `H`, and take all `H` translates. The union is a connected subtree by generation and contains the minimal invariant subtree, so the latter has finite quotient. Its fundamental group is `H` because `Y` is a tree and the action is free. It has no vertices of degree one, since each point of `Y` lies in a line or in a segment between two lines.

There is a simplicial isometric involution `κ` of `Y` conjugating each deck transformation `h` to `φ(h)`. To see this, suppress the degree-two vertices of the core graph, retaining the metric lengths of the resulting paths. The degree sum formula for a rank-two graph with minimum degree two gives either one vertex of degree four or two of degree three. In the first case the graph is a two-loop rose. In the second it is a theta graph or two loops joined by a segment. On a rose reverse each loop, on a theta graph exchange its branch vertices and reverse each of the three paths, and on two loops joined by a segment reverse both loops while fixing the segment. Each is an involution respecting path lengths and the original subdivision. Its induced map on the first integral homology group is minus the identity. By Nielsen's isomorphism from `Out(F₂)` to `GL(2,Z)`, this is the outer automorphism class of `φ`. Any lift of this graph involution to `Y` induces a representative of that outer class by conjugation on deck transformations. Composing with a deck transformation adjusts it to induce exactly `φ`. The square of the adjusted lift is a deck transformation and centralizes `H`, so it is the identity. This gives the asserted `κ`.

We obtain a second action of `Γ`, this time on `Y`, using `h` as a deck transformation and `t` as `κ`. The action is proper and cocompact since `H` is an index-two subgroup that acts freely and cocompactly. Fix a vertex `p₀` of `Y`. The orbit map from the Cayley tree of `Γ` in `t,ut,vt` to `Y` is a quasi-isometry, by the Švarc–Milnor lemma. Interpolate along edges by constant-speed geodesics. There is a constant depending only on this map such that the image of any two-sided Cayley geodesic lies within that constant of the geodesic in `Y` with the same limiting ends. For completeness in the situation used here, an axis of an infinite-order Cayley word has its ends mapped to the two ends of the target axis, by equivariance on the orbit of any one point. For a point on the mapped path, the tree projection to the target axis is visited in both directions from the point, since a path from the point to either end must pass through its projection. The lower quasi-isometry inequality bounds the parameter distance between the two visits by a fixed constant, since their images coincide. The upper inequality bounds the distance of the original point from the projection by another fixed constant. This proves the needed uniform bound. Consequently the axis in `Y` of every infinite-order cyclically reduced word in `t,ut,vt` passes within a uniform distance of `p₀`, because its Cayley axis passes through the identity.

Now let `x` be a vertex on a simple odd cycle in the reflection graph, and read its labels starting at `x`. At adjacent edges the labels must differ, since there is only one neighbor for each label and the cycle does not backtrack. This also holds at the initial vertex, so the resulting word in `Γ` is cyclically reduced and has odd length at least three. In the free product it has infinite order. It has the form `w t` with `w ∈ H`. It fixes `x` in the action on `F`, giving

```text
x = w x⁻¹ φ(w)⁻¹,
z = x φ(w),
z² = w φ(w).
```

The last element is nontrivial because it equals `(wt)²` in `Γ`. Left multiplication by `z` on `T` and the isometry `wκ` on `Y` have this same square. Their translation axes equal the axis of the square, which belongs to `Y`. The two isometries agree on that axis: both restrict to translations of the common line and their squares are the same translation. Hence for any axis vertex `p`,

```text
w κ(p) = z p,
w = z p κ(p)⁻¹,
φ(w) = w⁻¹ z² = κ(p) p⁻¹ z,
x = z φ(w)⁻¹ = p κ(p)⁻¹.
```

Choose an axis vertex `p` within the uniform bounded distance of `p₀`, allowing one extra unit for a vertex. This proves that all possible `x` on simple odd cycles belong to the image of one finite ball under `p ↦ p κ(p)⁻¹`. Deleting this finite image leaves a graph with no odd cycle, hence bipartite. This completes the three-center avoidance proof.

## Reproduction

Run `python verify.py` with Python 3.10 or later. The code checks the reflection identities and constructs the even paths for the explicit four-center set. It also checks lower-bound identities by exact free-word reduction. The general finite-deletion conclusion follows from the tree argument above.
