#!/usr/bin/env python3
"""Exact finite skew-lattice ring embedding test. Requires SymPy 1.14."""

import argparse
from itertools import combinations, permutations, product
import json
from pathlib import Path

from sympy import Matrix, ZZ, eye
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form


def validate(meet, join):
    n = len(meet)
    if n == 0 or len(join) != n:
        raise ValueError("meet and join must have the same positive order")
    for table in (meet, join):
        if any(len(row) != n or any(type(x) is not int or x not in range(n) for x in row)
               for row in table):
            raise ValueError("invalid table")
        if any(table[x][x] != x for x in range(n)):
            raise ValueError("nonidempotent table")
        if any(table[table[x][y]][z] != table[x][table[y][z]]
               for x, y, z in product(range(n), repeat=3)):
            raise ValueError("nonassociative table")
    for x, y in product(range(n), repeat=2):
        if not (meet[x][join[x][y]] == meet[join[y][x]][x] ==
                join[x][meet[x][y]] == join[meet[y][x]][x] == x):
            raise ValueError("failure of skew absorption")
    return n


def context_lattice(meet, join, cubic):
    n = len(meet)
    contexts = [*meet, tuple(range(n))]
    columns = set()
    for x, y in product(range(n), repeat=2):
        terms = [(x, 1), (y, 1), (join[x][y], -1)]
        xy = meet[x][y]
        if cubic:
            yx = meet[y][x]
            terms.extend(((yx, 1), (meet[xy][x], -1), (meet[yx][y], -1)))
        else:
            terms.append((xy, -1))
        for a, b in product(range(n + 1), repeat=2):
            column = [0] * n
            for letter, coef in terms:
                left = contexts[a][letter]
                both = left if b == n else meet[left][b]
                column[both] += coef
            if any(column):
                assert sum(map(abs, column)) <= 6
                columns.add(tuple(column))
    generator_matrix = Matrix(sorted(columns)).T if columns else Matrix(n, 0, [])
    return hermite_normal_form(generator_matrix)


def first_collision(lattice):
    n = lattice.rows
    basis = eye(n)
    for x, y in combinations(range(n), 2):
        difference = basis[:, x] - basis[:, y]
        if hermite_normal_form(lattice.row_join(difference)) == lattice:
            return x, y
    return None


def decide(meet, join, cubic):
    lattice = context_lattice(meet, join, cubic)
    collision = first_collision(lattice)
    if collision is not None:
        return {"embeds": False, "identified_elements": list(collision)}
    n, rank = lattice.shape
    smith = smith_normal_form(lattice, domain=ZZ)
    torsion_order = 1
    for index in range(rank):
        torsion_order *= abs(int(smith[index, index]))
    assert 1 <= torsion_order <= 6**n
    modulus = torsion_order * (2 * 6**n + 1)
    finite_lattice = hermite_normal_form(lattice.row_join(modulus * eye(n)))
    assert first_collision(finite_lattice) is None
    ring_order = abs(int(finite_lattice.det()))
    return {"embeds": True, "relation_rank": rank, "modulus": modulus,
            "ring_order": ring_order}


def primitive(perms):
    """Right primitive operations from normalized lower-row/upper-column permutations."""
    m = len(perms[0][0])
    rows, cols = len(perms), len(perms[0])
    assert all(len(row) == cols for row in perms)
    identity = tuple(range(m))
    assert all(tuple(sorted(p)) == identity for row in perms for p in row)
    assert all(p == identity for p in perms[0])
    assert all(row[0] == identity for row in perms)
    vertices = [(level, i, x) for level, length in ((1, cols), (0, rows))
                for i, x in product(range(length), range(m))]
    lookup = {x: i for i, x in enumerate(vertices)}
    meet, join = [], []
    for a in vertices:
        la, ia, xa = a
        meet_row, join_row = [], []
        for b in vertices:
            lb, ib, xb = b
            if la >= lb:
                below, above = b, a
            else:
                p = perms[ia][ib]
                below, above = (0, ia, p[xb]), (1, ib, p.index(xa))
            meet_row.append(lookup[below])
            join_row.append(lookup[above])
        meet.append(meet_row)
        join.append(join_row)
    return meet, join


def examples():
    points = list(product(range(2), repeat=2))
    rect_meet = [[points.index((i, l)) for k, l in points] for i, j in points]
    rect_join = [[rect_meet[y][x] for y in range(4)] for x in range(4)]
    chain_meet = [[min(i, j) for j in range(6)] for i in range(6)]
    chain_join = [[max(i, j) for j in range(6)] for i in range(6)]
    e = (0, 1, 2)
    free_cyclic = primitive([[e, e], [e, (1, 2, 0)]])
    involution = (1, 0, 2)
    fixed_point = primitive([[e, e], [e, involution]])
    e4 = (0, 1, 2, 3)
    several_orbits = primitive([[e4, e4], [e4, (1, 0, 3, 2)]])
    group = list(permutations(range(3)))
    e6 = tuple(range(6))
    left_generators = [tuple(group.index(tuple(g[v] for v in h)) for h in group)
                       for g in (involution, (1, 2, 0))]
    nonabelian = primitive([[e6, e6], [e6, left_generators[0]], [e6, left_generators[1]]])
    return [
        ("rectangle", (rect_meet, rect_join), True),
        ("six-level chain", (chain_meet, chain_join), True),
        ("free cyclic action", free_cyclic, True),
        ("free cyclic action with two orbits", several_orbits, True),
        ("commuting generator with fixed point", fixed_point, False),
        ("free nonabelian action", nonabelian, False),
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path)
    args = parser.parse_args()
    if args.table is None:
        cases = examples()
    else:
        table = json.loads(args.table.read_text())
        cases = [(args.table.name, (table["meet"], table["join"]), None)]
    for name, (meet, join), expected in cases:
        n = validate(meet, join)
        decisions = {key: decide(meet, join, cubic) for key, cubic in
                     (("quadratic", False), ("cubic", True))}
        if expected is not None:
            assert all(answer["embeds"] == expected for answer in decisions.values())
        print(json.dumps({"name": name, "order": n, **decisions}, sort_keys=True))


if __name__ == "__main__":
    main()
