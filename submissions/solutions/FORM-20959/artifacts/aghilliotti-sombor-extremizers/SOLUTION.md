# Euler–Sombor extremizers with prescribed domination number

Problem 5.1 of Sekar, Balachandran, Liu, Elumalai and Venkatakrishnan asks which unicyclic and bicyclic graphs are extremal for the Euler–Sombor index at a given domination number. We fix the order as in the surrounding extremal problems. For every order, ordinary domination number and excess one or two, the recurrence below gives the minimum, the maximum, and all extremal isomorphism types. It also detects empty parameter classes. [Source, printed page 74](https://doi.org/10.61091/ars167-04)

## The extremal family

Choose a spanning tree of a connected simple graph and mark the endpoints of its edges outside the tree. There are three chord patterns up to a permutation of the marks. A single chord uses two marks. Two chords either share an endpoint and use three marks or are disjoint and use four marks. Conversely, adding one of these patterns to a marked spanning tree gives the required edge excess whenever the chord edges are absent from the tree.

Construct marked ordered trees by adjoining child forests to roots. A tree state records its size, its set of used marks, its root mark, the final degree of its root, the final degrees of its marked vertices, and whether it has a parent. The final degree at a root is its number of children plus a reserved tree-parent incidence, if any, plus its chord incidences. A forest state also records the child count and the prospective parent's mark and degree. Combining two child portions requires disjoint marks, and a child cannot be attached by an edge reserved for a chord.

Fix a subset of the marks that are selected in a dominating set. The selected marks determine all chord-based domination. In a subtree, all proper descendants must be covered. Its root is either selected, unselected but covered, or unselected and awaiting coverage by its parent. Write A, B and C for the three least feasible selection sizes, with an absent entry for impossibility. If the root is selected, add one to the sum of the least of the three child entries. If the root is unselected and has chord-based coverage, sum the lesser of A and B for each child. Without chord-based coverage, the covered root case requires at least one child in status A, and the pending root case requires all children in status B. The mark constrains selection of the root when it is marked. A forest stores the sums needed for these updates, including the least partial sum with a selected child root. At a complete tree the pending root status is discarded. The least of the other two entries over all mark assignments is the graph's ordinary domination number.

Each compatible rule adds one local Euler–Sombor edge charge or zero. Keep one optimum per state for each direction. Replacing a child within the same state leaves the parent's compatibility, domination signature, and edge charges unchanged. If that replacement strictly improves the child score, it strictly improves the parent's score. Therefore only tied optimal children can occur in a winning construction. At the last step, add the chord charges using the stored final degrees of their endpoints, retain the requested domination number, and compare the resulting terminal values. Reconstruct the extremal family by taking every terminal state tied at the global optimum and following each compatible rule whose local charge and optimal child values equal the stored value of its parent. The resulting graphs give exactly the extrema up to isomorphism.

For m marks, with m at most four, a tree key has 3·2^m domination entries, and a forest key has 4·2^m. Every finite entry and each degree and size coordinate is at most n. Hence the number of states is polynomial in n for fixed excess. The transitions consider compatible pairs of state keys before reconstructing graphs. This bounds the number of algebraic operations with memoization. It leaves the output size and the bit complexity of exact radical comparison unrestricted.

## Verification

The Lean file verifies the complete graph-domain result. The main theorems are `problem5_1_minimizers`, `problem5_1_maximizers`, `extremalValue_exact`, and `extremal_family_backtracking`. The statements use actual finite simple graphs, graph isomorphisms, the least size of an actual dominating set, and Euler–Sombor scores computed from actual degrees. The file contains the spanning-tree representation, exact graph-to-state and state-to-graph translations, the domination and score identities, the bounded state optimizer, and the local backtracking proof.

Run the repository's Lean checker from the repository root.

```sh
python3 tools/lean_check.py --require-compile --sandbox --require-kernel-recheck submissions/solutions/FORM-20959/artifacts/aghilliotti-sombor-extremizers/Proof.lean
```

The accompanying implementation uses normalized squarefree radicals and integer square-root bounds. The Lean proof concerns the exact recurrence over real scores. The Python implementation and its radical comparison are checked separately. To compute the order-eight bicyclic slice with domination number three, or to check the finite control against nauty, run from the artifact directory.

```sh
python3 exact.py 8 3 2
python3 check_atlas.py PATH_TO_NAUTY --max-n 9
```

The nauty control enumerates the nonisomorphic graphs independently, computes domination by subset testing, compares scores with integer bounds, and compares every tied isomorphism type. Through order nine it covers 35 feasible parameter classes and 1,508 graphs.

## Closest prior results

Su and Tang classify the unrestricted fixed-order Euler–Sombor extrema of unicyclic and bicyclic graphs. Fang and Huang classify the top three values for fixed matching number in bicyclic graphs. Cao, Ren and Wang study the total-domination-number constraint for trees. These results use different feasible classes from the ordinary-domination-number slices here. The merged contribution under the same catalog ID treats Problem 5.2, which prescribes independence number in trees. [Su and Tang](https://doi.org/10.3934/math.2025289) · [Fang and Huang](https://doi.org/10.3934/math.20261505) · [Cao, Ren and Wang](https://doi.org/10.47443/ejm.2026.036) · [Merged Problem 5.2 contribution](https://github.com/Okidoki9903/unsolved-science/pull/769)
