# Bipartition, vertex colors, and Euler circuits in tantrix graphs

In the family defined below, the answer to §5 Question 5 of Burgiel and El-Hashash is affirmative for every number of colors. The exact answer to Question 7 is two colors for graphs with an edge and one color for the singleton exception. The answer to Question 3 is that every graph with an edge in this family is non-Eulerian. Questions 6 and 8 have uniform planarity and edge-coloring classifications. The result covers rotation and reflection conventions and the inclusion or exclusion of all-opposite tiles. The source’s §3 already shows bipartiteness and failure of Eulerianity for the three-color rotational graph with all-opposite tiles deleted. [Burgiel and El-Hashash, *Open questions on Tantrix graphs*, §§4–5](https://doi.org/10.1017/mag.2017.8)

Use n ≥ 2 colors on a 2n-gon, each marking two sides. The vertices are arrangements up to rotation, or arrangements up to rotations and reflections. The graph is simple and loopless. An edge swaps adjacent unequal sides, including the pair across any chosen cut. One may include all arrangements or delete the all-opposite arrangements, in which the two copies of every color occupy opposite sides. These are necklaces or bracelets of the multiset with two copies of every color, with the indicated optional deletion.

## Bipartition and chromatic number

Join the two occurrences of each color by a chord in the cyclic order and label a vertex by the parity of the number of crossing pairs of chords. Two colors cross exactly when their four endpoints alternate. Rotation and reflection preserve alternation. Swapping adjacent endpoints of distinct colors toggles whether those two colors cross. No other pair changes its crossing status. For a pair containing just one swapped color, the other swapped endpoint disappears on restricting to that pair of colors, so the cyclic order is unchanged. Thus the two parities give a bipartition for all four conventions.

The full graph has an edge for every n ≥ 2. Deleting all-opposite vertices leaves a single vertex when n=2, and still leaves edges for n≥3, as shown by the odd-degree witnesses below. This yields the exact chromatic number.

## Euler circuits

The following witnesses show an odd degree for all n≥3, including in the graphs with all-opposite arrangements deleted. A color will be called separated if its two occurrences are not adjacent on the circle. The set of separated colors is invariant under rotation and reflection.

If n≥3 is odd, start with the cyclic word 1122⋯nn. Only its n boundaries between equal-color blocks can be swapped. Each resulting arrangement has the two swapped colors as its separated-color set. These sets are distinct, since for n≥3 the unordered consecutive color pairs around the circle are distinct. No result is all-opposite because at least one color remains adjacent. The vertex therefore has odd degree n.

If n≥4 is even, start with the cyclic word 12213344⋯nn. There are four active boundaries involving colors 1 or 2: the two between colors 1 and 2, the boundary between 1 and 3, and the boundary between n and 1. The n−3 boundaries between consecutive colors 3 through n are also active. The two swaps involving 1 and 2 give 21213344⋯nn and 12123344⋯nn, each with separated set {1,2}. The next two boundaries give distinct sets {1,3} and {1,n}. Each remaining boundary between j and j+1 gives a distinct set {1,j,j+1}.

The two words with separated set {1,2} are also inequivalent. Their adjacent pair 33 lies in the same positions, so a rotation carrying one to the other would have to fix this pair as a set and hence be the identity. A reflection carrying one to the other would have to fix both 33 and 44 as sets. A reflection can preserve an adjacent side pair only by interchanging its endpoints, and the two adjacent pairs interchanged within a single reflection have opposite midpoints. The midpoints of 33 and 44 are separated by two side positions, less than the opposite distance n. Thus no such reflection exists. Every result still has some adjacent color pair, because at most three colors are separated. The vertex has odd degree n+1 in every graph under consideration.

When n=2, the full simple graph is a single edge. Its two vertices have odd degree. Deleting all-opposite arrangements leaves an edgeless singleton, which has the zero-length Euler circuit.

## Connectivity

The full graphs are connected because linear adjacent swaps sort any representative word to 1122⋯nn. The deletion graphs are also connected. For n=2 there is only one vertex. For n≥3 it suffices to construct detours in the rotational quotient, because its image in the reflection quotient is connected as well.

Fix an all-opposite word S. Its neighbors are obtained by swaps at the 2n positions around the circle, where swaps at opposite positions give rotationally equivalent neighbors. Distinct neighbors arise from distinct positions modulo n. Take two of them and fix a swap position i for the first. The second has two opposite choices j and j+n. At most one meets the pair of positions swapped at i. Indeed, only the starting positions i−1, i and i+1 meet that pair, the position i modulo n is excluded, and the two others differ by two, less than n. Choose the disjoint swap. Performing both swaps gives a common neighbor of the two chosen neighbors of S. The resulting word cannot be all-opposite. Its changed positions are the endpoints of the two disjoint adjacent pairs. A half-turn could preserve this four-element set only by sending the first pair onto the second, which would make their swap positions equal modulo n. To see this, the opposite of each endpoint must lie outside its own adjacent pair, so both opposites lie in the other pair. This proves the detour. A one-swap neighbor of S is never all-opposite, as its two changed adjacent positions are not opposite. Replacing visits to deleted vertices by these detours establishes connectivity of the remaining graph.

## Planarity

The rotational graphs are planar exactly for n=2. The reflection quotients are planar exactly for n=2 or 3. These classifications hold with either choice of whether to retain all-opposite arrangements.

For n≥4 in the rotational case, place a linear word with two copies each of 1, 2, and 3 first. Append fixed blocks 44,55,…,nn. These words represent distinct circular arrangements, since a rotation carrying one to another would fix the adjacent pair 44 in its fixed positions and must be the identity. For the reflection quotient use the same construction when n≥5. A reflection acting between any two of these words would have to preserve both fixed adjacent pairs 44 and 55, whose midpoints are not opposite. This is impossible. The arrangements are all retained after star deletion.

Linear adjacent swaps within the first six positions give a subgraph on 6!/2³ = 90 vertices. At any given one of its five swap positions, exactly 18 of the 90 words have equal endpoints there (choose the repeated color in three ways and arrange the remaining multiset in six ways). Thus there are (90−18)/2 = 36 distinct swap edges at each position. Swaps in different positions cannot yield the same unordered pair of words because the changed positions are determined by that pair. This bipartite subgraph has 180 edges, exceeding the planar bound 2·90−4.

The three-color rotational graph with the all-opposite vertices deleted has 14 vertices and 30 edges, as obtained by the exact regeneration in verify.py. This already exceeds twice its order minus four, and its nonplanarity was established in §3 of the source. The corresponding full graph contains it. The four-color bracelet graph with the all-opposite vertices deleted has 168 vertices and 522 edges by the same exact finite regeneration, exceeding 2·168−4. Its full graph again contains it.

For n=2 the graphs have at most one edge. For the full three-color bracelet graph, label four vertices B=001212, E=010122, H=011202 and I=012012, using colors 0,1,2. Directly from the swap operation, the degree-three vertices 001122, 010212, 012021 and 012102 attach to the four triples BEH, BEI, EHI and BHI respectively. The three remaining vertices 001221, 002112 and 011022 have degree two and attach to BE, BH and EH respectively. The four triples are the faces of a plane tetrahedral graph K₄ on B,E,H,I. Put a vertex inside each face and connect it to its three corners. Retain the three tetrahedral edges BE,BH,EH, subdividing each once, and delete the other original tetrahedral edges. The resulting plane graph has exactly the required adjacencies. Deleting the star I preserves planarity.

For any of the nonplanar graphs, one can construct a maximal planar spanning subgraph by starting with a spanning tree and considering all other edges in lexicographic order of their canonical word pairs. Add each edge whenever the resulting graph passes a planarity test. Planarity is hereditary under removing edges, so a rejected edge remains forbidden as the graph grows. The final spanning subgraph is therefore planar and inclusion-maximal.

## Edge chromatic number

By König’s line coloring theorem, the edge chromatic number in Question 8 equals the maximum degree. For n≥5 in any of the four graph families, this number is 2n.

To attain it, take an Euler circuit in the simple connected 4-regular graph on the residues modulo n whose edges have differences ±1 and ±2. Record the consecutive vertices of the circuit in cyclic order, omitting the repeated final vertex. This is a word of length 2n with exactly two copies of each color. Its 2n unordered cyclic adjacent color pairs are distinct because every edge of the 4-regular graph occurs once.

For each color record the shortest circular distance between its two occurrences. A swap of adjacent distinct colors changes exactly the two distances belonging to those colors, each by one. Indeed the circle has even length 2n, so moving one endpoint by one side changes its shortest distance to the other endpoint, even at an antipodal pair. The whole distance vector is invariant under rotation and reflection. It follows that different swaps in the Euler circuit word give different neighbor orbits. The word and its immediate neighbors are also non-star vertices. In an all-opposite word, every unordered adjacent color pair occurs in both halves. Swapping two consecutive positions changes at most the two pairs immediately outside the swapped positions, leaving repeated pairs for at least n−2 of the original n distinct unordered pairs. An Euler circuit word with all pairs distinct can therefore neither be an all-opposite word nor be one swap from it. All 2n neighbors survive deletion.

For n=4, the word 01012323 has eight distinct neighbors in all four variants, as verified directly from the eight swaps by verify.py. For n=3, direct regeneration gives degree maxima six in the full rotational graph and five in the other three cases. For n=2, the edge chromatic number is one in the full graphs and zero for the singleton graphs with deletion.

## Exact color-class sizes

The even-minus-odd vertex count can be computed for every n. Let ε = (−1)^{n(n−1)/2} and T = (2n)!/2ⁿ. For the full necklace graph the vertex count V and parity difference Δ are

    V = (T + n!)/(2n)
    Δ = n!(1+ε)/(2n).

For the full bracelet graph they are

    V = [T + (2n+1)n!]/(4n)
    Δ = n![1+ε+n(1+(−1)^{n−1})]/(4n).

For deleting all-opposite vertices, subtract (n−1)! from necklace V and ε(n−1)! from its Δ. In the bracelet case subtract (n−1)!/2 and ε(n−1)!/2 respectively for n≥3. For n=2 the corresponding subtractions are 1 and ε. The two part sizes are (V+Δ)/2 and (V−Δ)/2.

Here is the signed Burnside calculation. For a linear representative, the crossing parity is also the inversion parity. For each pair of colors a<b, the six possible subwords aabb, abab, abba, baab, baba, bbaa have inversion counts 0,1,2,2,3,4. Exactly the alternating ones are odd. Among all words, pair positions consecutively from the left and swap the first position pair with unequal colors. This is a sign-reversing involution on all words with such a pair. The n! remaining words have every position pair monochromatic and have positive sign.

The only nonidentity rotation that fixes any word is the half-turn, because an orbit of a word-preserving rotation has length dividing the multiplicity two. Its fixed words are uu with u a permutation of the colors. Inversions internal to the two copies occur in pairs, and the first copy compared with the second gives n(n−1)/2 inversions. All fixed words therefore have sign ε. A reflection through side gaps has no fixed positions. There are n! fixed words, all of form u followed by its reversal after choosing a cut on the axis, and all pairs of chords are nested rather than alternating. A reflection through two opposite side positions has n! fixed words, of form a u a reverse(u), with u a permutation of the other colors. The chord of a crosses each of the n−1 others. The other chords are mutually nested, so the sign is (−1)^{n−1}. There are n reflections of each kind. Applying Burnside separately to the two invariant parity classes gives the formulas, with the unsigned version giving the vertex counts. The all-opposite words correspond to permutations up to rotation or dihedral equivalence on n positions. Their sign is constant ε, yielding the subtractions.

As a consequence for Question 4, unequal part sizes in these formulas obstruct Hamiltonian cycles. For example, no full bracelet graph on an odd number of colors, and no star-deleted necklace graph with n≡2 or 3 mod 4, is Hamiltonian. The calculation leaves the balanced cases of Question 4 open. The underlying unsigned rotation count is an instance of the cyclic-arrangement enumeration cited by the source. [Hazel Perfect, *Concerning arrangements in a circle*, 1956](https://www.cambridge.org/core/journals/mathematical-gazette/article/2588-concerning-arrangements-in-a-circle/4C20F31BCBE3B88C0B3470343A6B05C4)

Run python3 verify.py to regenerate the graphs and check the parity counts, connectivity, and degrees of the explicit witnesses.

CrossingParity.lean checks the local crossing toggle, stability of the other two-color projections, and the parity change after summing over all pairs.
