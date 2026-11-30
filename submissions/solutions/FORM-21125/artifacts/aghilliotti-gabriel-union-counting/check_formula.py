"""Exact integer replay for the Gabriel union formula, with no dependencies."""
from fractions import Fraction as F
from itertools import combinations, product


def difference(p, q):
    return p[0] - q[0], p[1] - q[1]


def dot(p, q):
    return p[0] * q[0] + p[1] * q[1]


def cross(p, q):
    return p[0] * q[1] - p[1] * q[0]


def turn(a, b, c):
    return cross(difference(b, a), difference(c, a))


def hull(points):
    def chain(iterable):
        out = []
        for x in iterable:
            while len(out) >= 2 and turn(out[-2], out[-1], x) <= 0:
                out.pop()
            out.append(x)
        return out

    if len(points) < 2:
        return list(points)
    ordered = sorted(points)
    return chain(ordered)[:-1] + chain(reversed(ordered))[:-1]


def direct(points, q):
    return sum(any(dot(difference(x, q), difference(y, x)) > 0 for y in points)
               for x in points)


def via_hull(points, q):
    vertices = hull(points)
    if len(vertices) <= 1:
        return 0
    if len(vertices) == 2:
        a, b = vertices
        e = difference(b, a)
        t = dot(e, q)
        misses = int(t >= dot(e, a)) + int(t <= dot(e, b))
        misses += sum(dot(e, x) == t for x in points if x not in vertices)
        return len(points) - misses

    edges = list(zip(vertices, vertices[1:] + vertices[:1]))
    starts, ends = [], []
    sides = []
    for a, b in edges:
        e = difference(b, a)
        t = dot(e, q)
        starts.append(t - dot(e, a))
        ends.append(t - dot(e, b))
        sides.append(turn(a, b, q))

    strips = sum(a >= 0 and b <= 0 for a, b in zip(starts, ends))
    vertex_correction = sum(a < 0 and b > 0
                            for a, b in zip(starts, ends[-1:] + ends[:-1]))
    assert vertex_correction <= 1

    lines = 0
    outward_correction = 0
    interior_query_site = False
    for x in points:
        if x in vertices:
            continue
        for (a, b), side in zip(edges, sides):
            e = difference(b, a)
            if turn(a, b, x) == 0 and 0 < dot(e, difference(x, a)) < dot(e, e):
                if dot(e, difference(q, x)) == 0:
                    lines += 1
                    outward_correction += side < 0
                break
        else:
            interior_query_site |= x == q
    assert vertex_correction + outward_correction <= 1
    return len(points) - strips - vertex_correction - lines + outward_correction - interior_query_site



def check_incidence_reduction():
    # Counterclockwise normals for a polygon tangent to the radius-100 disk.
    normals = [(1, 0), (F(4, 5), F(3, 5)), (0, 1), (-1, 0), (0, -1)]
    radius = 100
    sites = set()
    for a, b in zip(normals, normals[1:] + normals[:1]):
        determinant = cross(a, b)
        sites.add((radius * (b[1]-a[1]) / F(determinant),
                   radius * (a[0]-b[0]) / F(determinant)))
    groups = [((1, 0), (0, 1), (-1, 0, 3)),
              ((F(4, 5), F(3, 5)), (F(-3, 5), F(4, 5)), (0, 1)),
              ((0, 1), (-1, 0), (-2, 0))]
    input_lines = []
    for n, d, offsets in groups:
        for c in offsets:
            sites.add((radius*n[0]+c*d[0], radius*n[1]+c*d[1]))
            input_lines.append((d, c))
    queries = list(product(range(-3, 4), repeat=2)) + [(F(5, 3), 0)]
    for q in queries:
        incidence_count = sum(dot(q, d) == c for d, c in input_lines)
        assert direct(sites, q) == len(input_lines) - incidence_count
    print(f"PASS {len(queries)} exact incidence-reduction comparisons")


def main():
    lattice = list(product(range(3), repeat=2))
    queries = list(product(range(-2, 5), repeat=2))
    count = 0
    for size in range(len(lattice) + 1):
        for points in combinations(lattice, size):
            for q in queries:
                expected = direct(points, q)
                actual = via_hull(points, q)
                assert actual == expected, (points, q, expected, actual)
                count += 1
    print(f"PASS {count} exact site-set/query comparisons")
    check_incidence_reduction()


if __name__ == "__main__":
    main()
