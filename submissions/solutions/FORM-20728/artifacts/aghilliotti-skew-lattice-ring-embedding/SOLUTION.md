# Ring embeddings of skew lattices

This answers Leech's Problems 1.2 and 1.3 in [Open problems from NCS 2018, §1, p. 2](https://dlib.si/details/URN:NBN:SI:DOC-S7NBAM3O). The first asks for a criterion for embedding a skew lattice into ring idempotents with meet given by multiplication and join given by one of two polynomials. The second asks for criteria for primitive skew lattices and for arbitrarily long skew chains.

The integer-span criterion below applies to all skew lattices and to each of the two joins separately. It gives an exact finite-table algorithm and an explicit finite ring size bound. For primitive skew lattices there is also a criterion involving only the actions of the two groups of coset permutations. The two joins are the quadratic `Q(x,y)=x+y−xy` and cubic `C(x,y)=x+y+yx−xyx−yxy`, as in [Leech's monograph, §6.1](https://www.hippocampus.si/ISBN/978-961-293-027-1.pdf).

## 1. An integer-span test

Let `S` be a skew lattice, `T=(S,∧)` its meet semigroup, and `T¹` the semigroup with a new identity adjoined. Form the free abelian group `F` with basis `e_x` indexed by `x∈S`, and define its bilinear ring multiplication by `e_x e_y=e_(x∧y)`. In the following formulas `e_1` means the identity operator on `F` for multiplication. For `p=Q` or `C`, let

    r_p(x,y) = p(e_x,e_y) − e_(x∨y),
    L_p = integer span of { e_a r_p(x,y) e_b : a,b∈T¹, x,y∈S }.

All generating vectors are computed just by looking up the meet and join tables. Membership means a finite integer combination, also when `S` is infinite.

**Theorem 1.** Fix either join polynomial `p`. There is an embedding using `p` if and only if `e_x−e_y∉L_p` for every distinct `x,y∈S`. In particular the answer for either allowed join is the disjunction of these two entirely internal tests.

**Proof.** Associativity follows by bilinear extension from the meet semigroup. Multiplication on each side by a basis element preserves `L_p` since it multiplies the corresponding context index inside `T¹`. Therefore `L_p` is a two-sided ideal. The quotient ring `F/L_p` maps each element `x` to the class of `e_x`. This preserves meet by the multiplication rule, and preserves join since the relation with `a=b=1` is among the generators. These classes are idempotent and the displayed condition makes the map injective. If a ring with identity is required, adjoin one via the usual integer unitization `ℤ⊕(F/L_p)`, keeping the quotient ring as an ideal. Conversely, any map preserving the two operations into a ring extends linearly to a ring map out of `F` because it preserves the basis multiplications. It kills every `r_p(x,y)` and every context translate. It therefore identifies any `x,y` with `e_x−e_y∈L_p`. ∎

This applies to any skew chain, with no restriction on its length, handedness or number of elements. For a finite table of order `n`, there are at most `(n+1)²n²` columns, each a vector in `ℤⁿ` with sum of absolute coefficients at most six. Compute the column Hermite normal form. Appending `e_x−e_y` and recomputing leaves that form unchanged precisely when the difference belongs to the lattice. This is a terminating exact test using integer arithmetic. Instead of recomputing a form, one can use back-substitution into the already computed lattice basis. Staying over the integers is essential because the additive quotient can have torsion.

**Finite ring bound.** For a successful test let `A=ℤⁿ/L_p`, the additive group of the quotient ring. Let `d` be the order of its finite torsion subgroup, with `d=1` when it is trivial. Smith normal form shows that `d` is the gcd of the nonzero maximal-rank minors of the generating matrix, or 1 in rank zero. By Hadamard's inequality, `d≤6ⁿ`. Put `m=d(2·6ⁿ+1)`. Every difference that is nonzero in `A` remains nonzero in `A/mA`:

- For a nonzero torsion difference, its lying in `mA` would force the multiplier to be torsion by projecting to the free quotient. But `m` kills all torsion.
- Otherwise its representative `v=e_x−e_y` is linearly independent of the rational column space of `L_p`. Choose independent columns spanning that space and a maximal-size nonzero minor after appending `v`. Hadamard bounds its absolute value by `sqrt(2)·6ⁿ<m`. If `v=l+mz` for `l∈L_p`, multilinearity gives a determinant divisible by `m` since the `l` part gives zero. This is impossible.

Consequently the quotient of `F/L_p` by its ideal of `m`-multiples still realizes the embedding and has at most `mⁿ` elements. To keep a unit, unitize with `ℤ/mℤ`; the new size is at most `m^(n+1)`. Thus all finite table instances can be decided exactly, and positive ones admit a bounded finite ring for the same join.

## 2. An intrinsic primitive criterion

Recall the standard coset coordinatization of a right primitive skew lattice `A>B`. Partition its upper class into `B`-cosets `A_i` and lower class into `A`-cosets `B_j`. For each pair there is a unique coset bijection `φ_ji:A_i→B_j` which sends each element to the unique element below it in that lower coset. Choose base indices 0 in each class, set `X=A_0`, and identify it with every `A_i` by `φ_0i⁻¹ φ_00` and with each `B_j` by `φ_j0`. Write `θ_ji` for `φ_ji` in these coordinates, so the base row and column are the identity. Let `G` be the subgroup of the permutation group of `X` generated by all `θ_ji`. Use the same construction after reversing handedness for a left primitive skew lattice. These are Leech's normalized P-graph coordinates. [Leech, Theorems 2.4.1–2.4.2 and Example 2.4.1](https://www.hippocampus.si/ISBN/978-961-293-027-1.pdf#page=66)

Write the upper and lower elements as `a(i,t)` and `b(j,u)`, with `t,u∈X`. In a right primitive algebra the product on each level picks its right operand and join picks its left operand. The mixed operations are

    a(i,t) ∧ b(j,u) = b(j,u),        b(j,u) ∧ a(i,t) = b(j,θ_ji(t)),
    a(i,t) ∨ b(j,u) = a(i,t),        b(j,u) ∨ a(i,t) = a(i,θ_ji⁻¹(u)).

Use both operations in reverse operand order for the opposite handedness.

**Theorem 2.** A primitive skew lattice embeds into a ring with one of the stated joins if and only if, in each handed factor, `G` is abelian and every nonidentity element of `G` has no fixed point on `X`. When the criterion holds there is an embedding using the cubic join. For a handed primitive algebra the same criterion gives an embedding using the quadratic join. These claims include infinite sets of cosets and infinite permutation groups.

**Necessity for a right-handed primitive algebra.** This reproduces the classical coset-translation calculation in [Leech, Example 2.4.1](https://www.hippocampus.si/ISBN/978-961-293-027-1.pdf#page=67) and [Cvetko-Vah, §§4–5 and Lemma 3](https://doi.org/10.1016/j.laa.2007.04.012). Unitize the target ring if needed. Choose compatible reference idempotents `e≥f` from base upper and lower cosets. The equality `e≥f` means `ef=fe=f`. Since multiplication in the upper class is right-zero, every `a` there satisfies `ea=a`, `ae=e`. Hence `a−e∈eR(1−e)`. Similarly `b−f∈fR(1−f)` for the lower class. Split `1=f+g+h` with `g=e−f` and `h=1−e`; the three idempotents are orthogonal. In Peirce coordinates write

    a=e+t+c,      t∈fRh, c∈gRh,
    b=f+d+u,      d∈fRg, u∈fRh.

Multiplication gives `ab=b` and `ba=f+d+t+dc`. Because the meet is right regular, `xyx=yx` and `yxy=xy`, so the cubic join equals the quadratic. Then `a∨b=a` and `b∨a=e+c+u−dc`. In the upper class, `c` is constant on a coset since it is unchanged by all maps `a↦b∨a`. If two upper elements `a_1,a_2` have the same `c`, fix any lower `b` and `(b∧a_1)∨a_2=a_1`, proving they are in one coset. Likewise `d` is constant on a lower coset, and same-`d` lower elements `b_1,b_2` satisfy `b_2∧(b_1∨a)=b_1` for any upper `a`. The zero values `c_0=d_0=0` correspond to `e,f`. Thus base row and column identifications preserve `t`, and the normalized permutation `θ_ji` is a translation by `d_j c_i` in the additive group `fRh` restricted to the common set of coordinates. The restriction of a translation to a nonempty set is the identity only for translation by zero, and a nonzero translation fixes no point. These translations commute. This proves necessity for the right factor. The left case follows by passing to the opposite ring.

**Passing to handed factors.** By the Kimura factorization, a primitive skew lattice is a subalgebra of the product of its left and right handed images, with elements of matching levels. For necessity, if the whole primitive skew lattice `S` embeds into a ring, its right-handed factor is also isomorphic to a subalgebra of `S`. Choose comparable reference elements `e≥f`; map upper elements `a` to `ea` and lower elements `b` to `fb`. Within a rectangular class, left multiplication by its reference chooses a constant first coordinate and preserves the second. Therefore these elements give one representative of every class in the right-handed quotient (the quotient by Green's `L` for the meet).

The representatives are closed under meet. Within a level, `(ea)(ea')=ea'` by `eae=e`, and similarly below. Across levels, `(ea)(fb)=fb` follows from `eae=e` and `ef=f`. The reverse product lies in the lower class and is fixed by left multiplication by `f`. Hence the representative meets are right regular, and the cubic join of representatives reduces to the quadratic. Two upper representatives have quadratic join equal to the first, as do two lower representatives. With an upper first and a lower second the join is the upper. With a lower first and an upper second the join belongs to the upper class, as it is the join in `S`, and is fixed by left multiplication by `e`: both operands and their product are fixed by that multiplication. It is therefore an upper representative. This proves closure under join, so the quotient restriction is an isomorphism. Reversing operands and using right multiplication by the reference gives the left-handed image. The preceding translation argument now applies to both.

**Sufficiency.** First use right-handed coordinates. Suppose `G` is abelian and acts freely, and choose one representative `x_o` per orbit `o`. Give `X` the injective coordinate assignment `t(g x_o)=(g,e_o)` in the abelian group `V=G⊕ℤ^(X/G)`, writing direct sums and using a different basis element `e_o` per orbit. This assignment changes by addition of `(θ,0)` under `θ∈G`.

Let `U=V⊕ℤ^(J)`, let `Y` be the free abelian group with generators `y_i` for upper coset indices and one extra generator `y_*`, and set `Z=ℤ`. Take the ring of additive endomorphisms of `U⊕Y⊕Z`. Define `c_i:Z→Y` by `c_i(1)=y_i`. Define `d_j:Y→U` by `d_j(y_i)=(θ_ji,0,0)` and `d_j(y_*)=(0,0,e_j)`. In particular the `c_i` are distinct and so are the `d_j`. An element of `V` is also viewed as a map `Z→U` by specifying the image of 1. Represent the upper and lower elements by the block matrices

    a(i,t) ↦ [ 1_U   0    t ]       b(j,u) ↦ [ 1_U  d_j   u ]
             [  0   1_Y  c_i ]                [  0    0    0 ]
             [  0    0    0 ]                 [  0    0    0 ].

The distinct selectors and slot coordinates make these assignments injective and distinguish the two levels. In the mixed products and joins, the argument for necessity gives precisely addition or subtraction of `d_jc_i=θ_ji` in the `V` coordinate. These are the prescribed coset maps and inverses. The diagonal-level operations also agree by direct multiplication. Use the opposite ring for a left-handed factor. Both preserve the cubic join because it equals the quadratic on a handed band. Taking the direct product of the two rings preserves the cubic polynomial coordinatewise, and composing with the Kimura map embeds every primitive algebra satisfying the two conditions. ∎

In particular, some primitive skew lattices have no ring representation for either join. Take two cosets at each level, each with three points. Make the normalized coset permutation at the nonbase pair a transposition, and all other normalized permutations the identity. The transposition fixes the third point. An abelian and free action is sufficient even when there are several orbits. Conversely, a free action of a nonabelian permutation group fails the criterion.

The coset coordinates and the ambient ring calculation are classical. The added equivalence is the criterion on the normalized actions, including sufficiency in an arbitrary abelian endomorphism ring and necessity for both handed quotients. The general integer-span criterion also applies when coset coordinates from different levels interact.

## Verification

`Embedding.lean` proves the all-input integer-span equivalence, including both join choices, the ideal-to-integer-span identification, and idempotence of the image. It uses an adjoined-identity semigroup ring, in which all residuals and their basis translates have zero coefficient at the new identity. `verify.py` implements the integer-span test for any finite skew-lattice table. Its built-in instances cover a rectangular band, a long ordinary chain, primitive actions with one and several free orbits, a commuting action with a fixed point and a free nonabelian action. The optional input JSON supplies zero-based square `meet` and `join` tables. The integer decisions in the script are exact. The universal criterion is established by Theorem 1, the size bound by the determinant argument, and the primitive criterion by Theorem 2.
