# Sharp Nordhaus–Gaddum bounds for the twelve P-matching parameters

Section 6 of Fenstermacher, Ganguly, Hedetniemi and Laskar asks for lower and upper bounds on the sum and product of the maximum P-matching numbers of a graph and its complement. The following bounds are sharp for every order for all twelve maximum parameters defined in their Examples 3.1–3.6 and Definitions 4.1–4.8. The ordinary matching number is included as well. [Source, §§3–4 and 6](https://arxiv.org/pdf/1805.03334).

## Result

Write m = floor(n/2), q = floor((n−1)/2), K = floor((n+2)/4), A = floor(n/3), and B = floor((n−A)/3). Put

~~~text
S = max(2K, A+B),
P = max(K², max_{1≤a≤A} a min(a, floor((n−a)/3))).
~~~

For n ≥ 5 the table gives the exact minima and maxima, taken over finite simple graphs with n vertices. Every minimum product is zero. A matching with one edge qualifies as disconnected and as isolate-free, using the survey's definitions. When no qualifying nonempty matching exists the parameter is zero.

| Matching type | Minimum sum | Maximum sum | Maximum product |
| --- | ---: | ---: | ---: |
| Ordinary, connected, isolate-free | m | 2m | m² |
| Induced | 1 | m+1 | floor((m+1)²/4) |
| Acyclic or bipartite | 1 | m+2 | floor((m+2)²/4) |
| Uniquely restricted or independent | 1 | 2m | m² |
| Disconnected | 1 | 2m−1 | m(m−1) |
| Open- or closed-neighborhood | 1 | 2m | m² |
| Vertex-irredundant | 0 | S | P |
| Edge-irredundant | q | 2q | q² |

For n = 4 the same table holds except that the minimum open-neighborhood sum is 2. For n = 3 the maximum sum and product for each non-irredundance type are 2 and 1. Their minimum sums are 1. For each irredundance type at order 3 the maximum sum is 1 and maximum product is zero. Its minimum sum is zero in the vertex-irredundant case and 1 in the edge-irredundant case. At order 2 all ordinary and non-irredundance parameters have sum 1 and product zero, while both irredundance parameters vanish. At orders zero and one all parameters vanish.

Here a neighborhood matching means that no two matching edges lie entirely in one open or closed neighborhood, as illustrated in Figures 5 and 6 of the survey. An edge-irredundant matching means that each matching edge has some endpoint adjacent to a vertex not saturated by the matching. A vertex-irredundant matching requires such an external vertex to be adjacent to just that endpoint among all vertices saturated by the matching.

## Ordinary, connected and isolate-free matchings

For any maximum ordinary matching of size a, its unsaturated vertices form an independent set. Thus the complement has matching number at least floor((n−2a)/2) = m−a.

For a connected graph the connected matching number equals the ordinary matching number by the survey's Theorem 3.3. Hence the same sum bound holds if both the graph and complement are connected. Otherwise assume G is disconnected and its complement is connected. Put a equal to the maximum ordinary matching number of a component of G, which is its connected matching number. Let a largest component H have c vertices and set r = n−c. If c ≤ ceil(n/2), the complete multipartite graph between components in the complement has an m-edge matching. Pairing vertices in the two largest parts at each step proves this, since the largest remaining part stays at most half the remaining order rounded up. If c > ceil(n/2), the complement within H has a matching of size at least floor(c/2)−a by the ordinary bound. Keep at most floor((c−r)/2) of its edges to leave r vertices of H unmatched and match the whole outside of H to those vertices by complement edges. This gives at least min(m,r+floor(c/2)−a) ≥ m−a complement edges. The isolate-free sum is at least the connected sum by Proposition 3.1 of the survey. The complete graph attains all three lower bounds.

The upper bounds m for each graph are universal. To attain m in both, take a path on 2m vertices, with an extra vertex when n is odd. For 2m ≥ 4 the path and its complement on those vertices are connected and have perfect matchings. For the complement, pair i with i+m for 1 ≤ i ≤ m. Its two path endpoints are adjacent in the complement and every other vertex is adjacent to at least one of them. At order 3 the path itself gives a one-edge matching in each color.

## Induced, acyclic and bipartite matchings

Let U be the endpoints of a matching of size a of the specified type in G, and let W be the endpoints of one of size b of the same type in the complement. For induced matchings each vertex of G[U∩W] has at most one neighbor and at most one nonneighbor within the intersection, excluding itself. A three-vertex intersection would therefore have all degrees one, which is impossible. Thus |U∩W| ≤ 2, and a+b ≤ m+1.

For acyclic matchings both the graph and its complement on the intersection are forests. With t = |U∩W| ≥ 1 this gives binomial(t,2) ≤ 2(t−1), hence t ≤ 4. For bipartite matchings, either of the two independent parts on the intersection is a clique in its bipartite complement, so each part has size at most two. This again gives a+b ≤ m+2. The product bounds follow from balancing the two integer summands of the maximum sum.

For induced matchings and m ≥ 3, choose a,b as nearly equal as possible with a+b=m+1. Build a matching on U and a complement matching on W with two common vertices. In G the two common vertices form an edge of the U matching. In the W matching they belong to distinct edges, so the prescribed complement on W also requires a G edge on the common pair. The two prescriptions agree on their only common pair. Take U∪W within n vertices. For n=4 or 5 extend two disjoint edges on four vertices, whose complement contains an edge. The acyclic and bipartite bounds are attained by taking U∩W to be a four-vertex path, whose complement is also a path with a perfect matching. Extend the prescribed induced graphs on U and the complement on W with disjoint matching edges outside the intersection. Balanced a,b with a+b=m+2 both satisfy a,b≥2. The complete graph gives the lower sum 1 in all three types.

## Uniquely restricted, independent and neighborhood matchings

For uniquely restricted matchings, use a graph of order 2m for which the graph and its complement both have unique perfect matchings. A four-vertex path has this property. For an order-six base use edges

~~~text
01, 02, 03, 05, 12, 14, 23.
~~~

The red perfect matching is forced by pendant vertices 5 and 4, giving 05,14,23. In the complement vertex 0 first forces 04, after which vertex 2 forces 25, leaving 13. To add four vertices, take a new path a−b−c−d and join every original vertex to both b and c and to neither a nor d. In the graph the forced pendant edges are ab and cd. In the complement the forced pendant edges are bd and ac. In each case the remaining perfect matching is unique by the induction hypothesis. The two bases cover all even orders at least four. At odd orders at least five leave one vertex outside the induced matching. The complete graph gives lower sum 1, since any induced complete graph on four or more vertices of even order has multiple perfect matchings.

For independent matchings, on two parts X,Y of order m≥2, take X complete, Y independent, and exactly a perfect matching across. Those cross edges have independent endpoints on the Y side. The complement has X independent and all cross edges except the original matching, so a cyclic shift gives its required matching. Add an unused vertex for odd order. The complete graph gives lower sum 1.

For the neighborhood variants, take two equal parts X,Y of size m≥2 and let G be complete bipartite minus a perfect matching. In this bipartite graph each closed neighborhood is a star, in which no two matching edges can lie. A shifted cross matching attains m. The complement consists of two cliques joined by the missing cross matching. Use that cross matching. A vertex is incident to just one cross matching edge and has no other neighbor in the opposite clique. Thus its closed neighborhood contains endpoints of at most one cross matching edge. For odd order add a vertex to Y adjacent in G to all of X and to none of Y. It does not affect the argument. This also supplies the open-neighborhood bound because open neighborhoods are contained in closed neighborhoods. The complete graph has closed-neighborhood maximum 1 whenever n≥2. It has open-neighborhood maximum 1 when n≤3 or n≥5, and maximum 2 at n=4. At order 4, a sum of 1 would require one graph to be edgeless and the other complete, which instead gives 2. In all these rows each graph's maximum size is at most m.

## Disconnected matchings

For m≥2 it is impossible for both graphs to have disconnected matchings of size m. If U and W are their endpoint sets of size 2m, each omits at most one vertex. Every component of G[U] contains a matching edge and has at least two vertices. Therefore U∩W meets at least two components of G[U], so its complement is connected. Since W contains at most one vertex outside U∩W, that vertex would have to be isolated to make the complement on W disconnected. It could then not be saturated by the required matching. Consequently the sum is at most 2m−1 and the product is at most m(m−1).

For n=4 or 5 take two separate edges and leave any fifth vertex outside the four matching endpoints. The complement has an edge and one-edge matchings qualify. For even n≥6 partition vertices into three parts A_0,B_0,C_0 of sizes 2,2,n−4. Take the first part as a separate K_2. Join all vertices of B_0 to all vertices of C_0, with no edges inside B_0. On C_0 take a perfect matching when |C_0|≥4, and leave C_0 edgeless when |C_0|=2. The graph has a disconnected perfect matching, using two cross edges at B_0 and any remaining chosen edges of C_0. In the complement on B_0∪C_0 the two parts are separate components and each has a perfect matching. If C_0 was matched in G, a cyclic shift of pairs gives a disjoint perfect matching in its complement. These yield m and m−1. For odd n≥7 leave the extra vertex unused. A complete graph and its edgeless complement give the lower sum 1.

## Vertex-irredundant matchings

Write red for G and blue for its complement. For each red matching edge select one external private neighbor of an endpoint. If the matching has size a, its selected witnesses form a set X of a vertices disjoint from the endpoint set U of size 2a. These witnesses are distinct, and their private targets are distinct, one in each matching edge. In blue use Y,W for a matching of size b. In particular a,b ≤ A.

Assume a≥b≥1. If X∩Y is nonempty and h = |X∩Y|, any common witness has at most one red and one blue edge to U∩W. Thus |U∩W| ≤ 2. Since the h common witnesses are outside U∪W, this gives 2(a+b)−n+h ≤ 2.

For disjoint X,Y put x = |X∩W| and y = |Y∩U|. Every one of the xy edges between these two sets has a color. There are at most min(x,y) red edges among them because red witnesses each have exactly one private target in U and the targets are distinct. The analogous bound holds for blue edges. Thus either x or y is zero, or both are at most two. The sizes imply

~~~text
x ≥ a+3b−n,
y ≥ 3a+b−n.
~~~

For example, the vertices outside W that are not in Y number n−3b, and X is disjoint from Y. If either x or y is zero, then a+3b≤n. If both are positive, then 4(a+b)−2n≤x+y≤4.

These observations imply that either a+3b≤n or a+b≤2K. For clarity, when n is 2 or 3 modulo 4 the bound a+b≤floor(n/2)+1 already gives 2K. When n=4k, the one case to exclude is a+b=2k+1. There cannot be a shared witness since 2(a+b)−n=2. If b≤k−1 then a+3b≤n. Otherwise b=k and a=k+1, which would require x≥1,y≥3 in the disjoint case and violates the bounds unless one is zero, which the size inequalities exclude. When n=4k+1, a+b=2k+1 implies a+3b≤n because b≤k. Cases with one matching number zero fit the resulting bounds directly.

In the balanced region a+b≤2K, the sum is at most 2K and the product at most K². In the region a+3b≤n, maximize a+min(a,floor((n−a)/3)) over a≤A. This expression is nondecreasing in a and reaches A+B. The product gives the maximum in the definition of P. It remains to attain the candidate pairs.

For a≥3, a≥b≥1, 3a≤n and a+3b≤n, choose disjoint witness sets X,Y of sizes a,b. Choose a 2b-element endpoint set W outside X∪Y. Prescribe blue a matching on W, and an edge from each Y witness to one endpoint of a different blue matching edge. Prescribe every other Y–W edge red. Choose any 2a-element U outside X. The prescribed blue edges form b disjoint paths of length two, so the available graph on U excluding those edges has minimum degree at least 2a−3 ≥ a. It has a perfect matching. Indeed, in an even-order graph of order 2a and minimum degree a, a maximum nonperfect matching would leave two vertices unmatched. If no matched edge could be replaced by two edges from those vertices, their total degree would be at most twice the size of the matching, less than 2a. Color a perfect matching of the available graph red. Assign each witness in X to one endpoint of a distinct red matching edge, color its target edge red and all other edges from that witness to U blue. This does not conflict with the blue prescriptions because X is outside W∪Y. All remaining edges may be assigned arbitrarily. Pairs with a≤2 cannot improve either objective beyond the balanced construction for n≥6, and n=4,5 are handled by a four-vertex path with any extra vertex unused.

For the balanced pair (k,k) with k≥2, use n=4k−2, then leave additional vertices unused as required. Choose disjoint witness sets X,Y of size k and a remaining set R of size 2k−2. Choose X_0⊆X and Y_0⊆Y of size two each. Use red endpoints U=Y_0∪R and blue endpoints W=X_0∪R. On X_0×Y_0 use one red and one blue perfect matching, prescribing the witness targets on this rectangle in the two respective colors. The red matching on U pairs the two Y_0 vertices to distinct vertices of R and then pairs the remaining vertices of R. The blue matching on W pairs the two X_0 vertices to distinct vertices of R and pairs the remaining vertices of R without duplicating any red edge. When k=2 the remaining vertices are absent. When k=3 choose disjoint pairs of attachment vertices in R for the red and blue matchings, leaving a different residual pair in each. For k≥4 use the same two attachment vertices and two edge-disjoint perfect matchings on the even set of at least four residual vertices. Each witness in X_0 already has a target in Y_0, so its edges to R are all blue. Each witness in Y_0 already has a target in X_0, so its edges to R are all red. These assignments agree with the prescribed matching edges. Assign the other witnesses distinct targets on the residual matched edges of their color. Those witnesses are outside the other color's endpoint and witness sets, so no conflicts arise. This realizes the balanced pair and completes both upper bounds. At n=3 both colors cannot support a vertex-irredundant matching, because each such matching requires two edges of its color. A path realizes one. Complete and edgeless graphs have vertex-irredundant number zero, giving the minimum sum.

## Edge-irredundant matchings

Each edge-irredundant matching needs at least one unsaturated vertex, so its size is at most q. For odd n=2q+1≥5, take one witness v and two parts X,Y of size q. Color v–X red and v–Y blue. On X×Y prescribe a red perfect matching and a disjoint blue perfect matching, obtainable by a cyclic shift. Each matching uses v for all its witnesses. For even order add a vertex unused in the two matchings. At n=4 a path gives one in each color. At n=3 there are too few edges for both colors to have a certifying pair of incident edges, but one color always has two incident edges.

The minimum sum is q, attained by the complete graph and its edgeless complement. To prove the lower bound, take a vertex v and assume it has at least as many red neighbors A_1 as blue neighbors B_1, reversing the names of the colors if necessary. Let r be the maximum size of a red matching within A_1. If r≥floor((|A_1|−|B_1|)/2), use that many red internal edges and match all B_1 vertices across to distinct remaining vertices of A_1. The internal edges are witnessed by v. Each cross edge has one endpoint in each part, so it is witnessed by v in its own color. This attains q in the sum.

Otherwise use a maximum internal red matching and let T be its remaining vertices in A_1, a blue clique. Pair all B_1 across into T. If n is even, the remaining vertices of T form an odd set. Reserve one as a blue witness and pair all the others within that blue clique. Together with the red internal matching and the cross edges this gives q in the sum.

Now suppose n=2q+1 is odd and the sum were at most q−1. Under the same construction the remaining vertices of T form an even set of size at least two. Reserve two of them, y and z, and pair the rest in blue with y as the witness. This gives precisely q−1 edges in the sum, with all cross edges witnessed by v in their own color. For every injection pairing B_1 into T this yields a red matching and a blue matching each at its graph's maximum, since their sum is q−1 by assumption. Consequently the number of red cross edges is independent of the injection. Holding the images of other B_1 vertices fixed and varying the image of one vertex in B_1 proves that each B_1 vertex sees all of T in a single color.

If a vertex w of B_1 has all blue edges to T, replace its blue cross matching edge ws by the blue edge wv and add sz in blue. The witness y is blue-adjacent to z and s, and also to every B_1 vertex of a blue cross edge. It thus witnesses all the amended blue edges and all retained ones, contradicting maximality of the blue count. Therefore every B_1 vertex sees T in red. If B_1 has two distinct vertices w,w′, no member of B_1 is used in the blue matching. Add the blue edge vw with witness w′, another contradiction. Consequently every vertex in the original graph has minority degree at most one. All red degrees belong to {0,1,n−2,n−1}.

For odd n≥5, such a graph must have an isolated or universal vertex. In their absence let h,l count degrees n−2 and 1. If both are at least two, the cross edge counts in the graph and in its complement give h(l−1)≤l and l(h−1)≤h, forcing h=l=2. If either count is zero then all degrees are odd on an odd number of vertices. If h=1, the high vertex uses up the degree of n−2 leaves and the remaining degree-one vertex has no possible neighbor. The case l=1 follows by complementation. Thus by swapping colors we may assume a universal vertex v. If there are no degree-one vertices, the graph after removing v has minimum degree at least n−3, hence has a perfect matching by the minimum-degree argument above. The matching is witnessed by v. If there is one degree-one vertex, the other n−1 vertices form a clique and the low vertex is attached to v alone. Match v with that low vertex and leave one clique vertex as a witness for all q edges. If there are two or more degree-one vertices, their common neighbor is v and no other vertex can have degree n−2 or n−1. The graph is a star, whose edge-irredundant matching number is 1, and its complement contains a clique on n−1 vertices, giving q−1. In every case the sum is at least q, a contradiction.

## Small orders and minimum products

A graph and its complement have at least one edge in total for n≥2, so each non-irredundance row has sum at least one. For n=3 a path and its complement both have an edge, giving all their maximum values. For n=2 exactly one graph has an edge, and neither graph has an external witness. At orders zero and one there are no edges. The edgeless graph gives product zero for every row at every order. This completes all the stated bounds.

## Reproduction

Run `python verify.py` with Python 3.10 or newer. It enumerates all matchings and checks all 1,100 labeled graphs of orders zero through five and their complements. It separately constructs every upper-bound witness at orders 6 through 60 and verifies the matching properties directly. `WitnessCounts.lean` checks the private-witness rectangle count and the boundary arithmetic in the vertex-irredundant upper bound.
