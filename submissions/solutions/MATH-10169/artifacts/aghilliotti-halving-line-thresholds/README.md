# Three planar halving bounds and crossing-conjecture thresholds

For even \(n\), let \(h(P)\) count lines through two points of a general-position set \(P\) that leave \((n-2)/2\) points in each open half-plane. Let \(c(P)\) count crossing pairs of edges in the straight-line complete graph on \(P\).

| \(n\) | Verified \(h(P)\) | Verified \(c(P)\) | October 2026 planar bound | Aichholzer construction \(h\) | rcn-records construction \(h\) | Pseudoline lower bound |
|---:|---:|---:|---:|---:|---:|---:|
| 72 | 221 | 382,455 | 216 | 211 | 219 | 229 |
| 84 | 271 | 717,528 | 266 | 264 | 269 | 282 |
| 96 | 320 | 1,240,748 | 315 | 308 | 311 | 345 |

The three new witnesses each exceed the October 2026 paper's lower bound by five. They also exceed the halving counts of the two sets of public crossing-optimized constructions checked here. These are finite lower bounds on the maximum number of planar halving lines.

- The published planar bounds and coordinate witnesses are in Table 1 and Appendix A2–A4 of Rodrigo, Lantarón and López. [Axioms 15(10), 771](https://doi.org/10.3390/axioms15100771)
- The Aichholzer coordinates are preserved by Leaps in Bounds at commit `b6fe21897d32d850bd845f30088614eb1cc083a8`. [72-point coordinates](https://github.com/daniel-munro/leaps-in-bounds/blob/b6fe21897d32d850bd845f30088614eb1cc083a8/certificates/rectilinear-crossing/rectilinear-crossing-72-upper-380925.yml) · [84-point coordinates](https://github.com/daniel-munro/leaps-in-bounds/blob/b6fe21897d32d850bd845f30088614eb1cc083a8/certificates/rectilinear-crossing/rectilinear-crossing-84-upper-717276.yml) · [96-point coordinates](https://github.com/daniel-munro/leaps-in-bounds/blob/b6fe21897d32d850bd845f30088614eb1cc083a8/certificates/rectilinear-crossing/rectilinear-crossing-96-upper-1238662.yml)
- The rcn-records sets are at commit `c711665081d6cb320af57da2b2bb9d769f5c05e3`. [72-point coordinates](https://github.com/rhyschappell/rcn-records/blob/c711665081d6cb320af57da2b2bb9d769f5c05e3/records/n072.asc) · [84-point coordinates](https://github.com/rhyschappell/rcn-records/blob/c711665081d6cb320af57da2b2bb9d769f5c05e3/records/n084.asc) · [96-point coordinates](https://github.com/rhyschappell/rcn-records/blob/c711665081d6cb320af57da2b2bb9d769f5c05e3/records/n096.asc)
- The pseudoline bounds in Bereg and Haghpanah's Table 1 apply to a broader class of arrangements. [New Algorithms and Bounds for Halving Pseudolines](https://par.nsf.gov/servlets/purl/10196126)
- Özdemir reports a subsequent crossing upper bound of 1,238,544 at 96 points. Its coordinate archive was unavailable through the retrieval service, so its halving count remains unchecked here. [Crossing report](https://keremozdemir.de/discoveries/) · [Coordinate archive DOI](https://doi.org/10.5281/zenodo.23670455)

## Reduction

The catalog conjecture asserts that every crossing-minimizing set maximizes the number of halving lines. Let \(U_n\) be a certified upper bound on the minimum of \(c\), and let \(H_n\) be a certified lower bound on the maximum of \(h\). If the conjecture holds, some point set satisfies both \(c(P)\le U_n\) and \(h(P)\ge H_n\). Proving the two inequalities infeasible at even one size would refute the conjecture.

The three pairs \((U_n,H_n)\) certified by the rcn-records crossing witnesses and the integer halving witnesses in this contribution are \((380902,221)\) at 72 points, \((717253,271)\) at 84 points and \((1238567,320)\) at 96 points. The supplied halving witnesses exceed the corresponding crossing thresholds. Joint feasibility is open.

There is a separate sufficient criterion at 30 points. The exact crossing minimum is 9,726, and the pinned rcn-records set attains it with 69 halving lines. Any 30-point set with at least 70 halving lines would therefore refute the universal conjecture. [Proof of the crossing minimum](https://arxiv.org/abs/1009.4736) · [Public 30-point set](https://github.com/rhyschappell/rcn-records/blob/c711665081d6cb320af57da2b2bb9d769f5c05e3/records/n030.asc)

## Reproduction

Run `python3 verify.py` in this directory using Python 3.10 or later. The program rejects duplicate and collinear points. It checks halving counts both by determinants and by an independent rational sweep of dual lines. It checks crossing counts both by direct segment-intersection tests and by the identity
\[
c(P)=3\binom n4-\sum_{i<j} L_{ij}(n-2-L_{ij}),
\]
where \(L_{ij}\) is the number of points left of the directed pair \((p_i,p_j)\). Each convex four-set contributes two separating pairs to the sum, and each nonconvex four-set contributes three.

To audit the rcn-records counts used in the reduction, download the linked coordinate files, remove the first line containing the size, and run `python3 exact.py` on them. For the Leaps in Bounds certificates, extract the coordinate rows from the YAML literal block and replace each coordinate-separating comma with a space.

To reproduce the search from the rcn-records coordinates, compile `sweep.cpp` with `g++ -std=c++17 -O3 -Wall -Wextra sweep.cpp -o sweep`. For each \(n\), run `./sweep INPUT OUTPUT SEED 6000 0.45` with seeds 2072, 2084 and 2096. The search moves one point along a sampled line and tests the open intervals separated by lines through fixed pairs. It uses floating point to propose coordinates, rounds the resulting witness to an integer grid, and relies on exact verification for the final counts. Search trajectories can vary by compiler and standard library.
