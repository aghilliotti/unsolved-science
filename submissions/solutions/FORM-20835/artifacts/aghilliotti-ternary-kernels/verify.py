"""Check the degree-three reduction by eliminating the actual graph adjacency."""

import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def reduction(variables, clauses):
    rows = [[("t",), ("nt",)]]
    rows.extend([("x", i), ("y", i), ("nt",)] for i in range(variables))
    for j, (i1, i2, i3) in enumerate(clauses):
        x1, x2, x3 = [("x", i) for i in (i1, i2, i3)]
        s, a, b = ("s", j), ("a", j), ("b", j)
        u, v, w, k, z, h = [(name, j) for name in "uvwkzh"]
        rows += [
            [x1, x2, u], [u, v], [v, x3, w], [w, k],
            [k, s, z], [z, h], [h, ("nt",)],
            [s, a, ("t",)], [s, b, ("nt",)],
        ]
    uses = {}
    split_rows = []
    for row in rows:
        split_row = []
        for name in row:
            count = uses.get(name, 0)
            split_row.append((name, 2 * count))
            uses[name] = count + 1
        split_rows.append(split_row)
    for name, count in uses.items():
        split_rows.extend([(name, i), (name, i + 1)] for i in range(2 * count - 2))
    columns = {
        coordinate: len(split_rows) + i
        for i, coordinate in enumerate(
            (name, k) for name, count in uses.items() for k in range(2 * count - 1)
        )
    }
    graph = [set() for _ in range(len(split_rows) + len(columns))]
    for i, row in enumerate(split_rows):
        for coordinate in row:
            j = columns[coordinate]
            assert j not in graph[i]
            graph[i].add(j)
            graph[j].add(i)
    return graph, len(split_rows)


def echelon(rows, rank_limit=None):
    pivots = {}
    for source in rows:
        row = {column: Fraction(value) for column, value in source.items() if value}
        while row:
            col = min(row)
            value = row[col]
            if col not in pivots:
                pivots[col] = {j: v / value for j, v in row.items()}
                if len(pivots) == rank_limit:
                    return pivots
                break
            for j, entry in pivots[col].items():
                updated = row.get(j, 0) - value * entry
                if updated:
                    row[j] = updated
                else:
                    row.pop(j, None)
    return pivots


def bounded_kernel_rank(graph, bounds):
    size = len(graph)
    pivots = echelon({j: 1 for j in row} for row in graph)
    free = sorted(set(range(size)) - pivots.keys())
    back_substitution = [
        (i, [(j, x) for j, x in pivots[i].items() if j != i])
        for i in sorted(pivots, reverse=True)
    ]
    def qualifying_free_vectors():
        for payload in product(*(range(-bounds[i], bounds[i] + 1) for i in free)):
            vector = dict(zip(free, payload))
            for i, entries in back_substitution:
                value = -sum(entry * vector[j] for j, entry in entries)
                if value.denominator != 1 or abs(value) > bounds[i]:
                    break
                vector[i] = value
            else:
                yield dict(enumerate(payload))

    return len(free), len(echelon(qualifying_free_vectors(), rank_limit=len(free)))


def ternary_kernel_rank(graph):
    return bounded_kernel_rank(graph, [1] * len(graph))


def twin_quotient_rank(graph):
    classes = {}
    for vertex, neighbors in enumerate(graph):
        classes.setdefault(frozenset(neighbors), []).append(vertex)
    blocks = list(classes.values())
    labels = {vertex: i for i, block in enumerate(blocks) for vertex in block}
    quotient = [{labels[w] for w in graph[block[0]]} for block in blocks]
    rank = len(echelon({j: 1 for j in row} for row in quotient))
    cap = (2 * rank + 1) ** rank
    quotient_nullity, boxed_rank = bounded_kernel_rank(
        quotient, [min(len(block), cap) for block in blocks],
    )
    difference_dimension = len(graph) - len(blocks)
    return quotient_nullity + difference_dimension, boxed_rank + difference_dimension


def verify_instance(variables, clauses):
    graph, partition = reduction(variables, clauses)
    assert max(map(len, graph)) <= 3
    assert all((i < partition) != (j < partition) for i, adj in enumerate(graph) for j in adj)
    reachable = {0}
    todo = [0]
    while todo:
        for j in graph[todo.pop()] - reachable:
            reachable.add(j)
            todo.append(j)
    assert len(reachable) == len(graph)
    nullity, ternary_rank = ternary_kernel_rank(graph)
    assert nullity == variables + 1
    expected = any(
        all(sum(assignment[i] for i in clause) == 1 for clause in clauses)
        for assignment in product((0, 1), repeat=variables)
    )
    assert ternary_rank == variables + int(expected)
    return expected, len(graph)


def cross_check_small_graphs():
    checked = 0
    for order in range(5):
        edges = tuple(combinations(range(order), 2))
        for active in product((False, True), repeat=len(edges)):
            graph = [set() for _ in range(order)]
            for (x, y), include in zip(edges, active):
                if include:
                    graph[x].add(y)
                    graph[y].add(x)
            direct = (
                dict(enumerate(vector))
                for vector in product((-1, 0, 1), repeat=order)
                if all(sum(vector[j] for j in row) == 0 for row in graph)
            )
            _, span = ternary_kernel_rank(graph)
            assert span == len(echelon(direct))
            assert ternary_kernel_rank(graph) == twin_quotient_rank(graph)
            checked += 1
    return checked


def check_twin_threshold():
    edges = [(i, (i + 1) % 6) for i in range(6)] + [(0, 6)]
    graph = [set() for _ in range(7)]
    for x, y in edges:
        graph[x].add(y)
        graph[y].add(x)
    assert ternary_kernel_rank(graph) == (1, 0)
    assert twin_quotient_rank(graph) == (1, 0)
    graph[0].add(7)
    graph.append({0})
    assert ternary_kernel_rank(graph) == (2, 2)
    assert twin_quotient_rank(graph) == (2, 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--graph", type=Path,
        help="Classify an input simple graph with keys 'order' and 'edges' and zero-based vertices.",
    )
    parser.add_argument(
        "--twin-quotient", action="store_true",
        help="Classify --graph through capped integer coordinates on the false-twin quotient.",
    )
    args = parser.parse_args()
    if args.graph is not None:
        data = json.loads(args.graph.read_text())
        order = data["order"]
        if type(order) is not int or order < 0:
            parser.error("order must be a nonnegative integer")
        graph = [set() for _ in range(order)]
        for x, y in data["edges"]:
            if type(x) is not int or type(y) is not int or not (0 <= x < order and 0 <= y < order):
                parser.error("edge endpoints must be valid vertex indices")
            if x == y or y in graph[x]:
                parser.error("the graph must have no loops or repeated edges")
            graph[x].add(y)
            graph[y].add(x)
        recognize = twin_quotient_rank if args.twin_quotient else ternary_kernel_rank
        nullity, ternary_rank = recognize(graph)
        print(json.dumps({
            "nullity": nullity,
            "ternary_span_dimension": ternary_rank,
            "has_ternary_basis": nullity == ternary_rank,
        }))
        return

    triples = list(combinations(range(4), 3))
    cases = [tuple(clause for clause, included in zip(triples, mask) if included)
             for mask in product((False, True), repeat=len(triples))]
    reports = [verify_instance(4, instance) for instance in cases]
    print(f"Checked {len(reports)} exact graph adjacency kernels, "
          f"{sum(result for result, _ in reports)} satisfiable and "
          f"{sum(not result for result, _ in reports)} unsatisfiable. "
          f"Largest graph has {max(order for _, order in reports)} vertices.")
    print(f"Cross-checked pivot-based recognition on {cross_check_small_graphs()} labeled graphs.")
    check_twin_threshold()
    print("Checked that duplicating the leaf of a six-cycle with a leaf changes rejection to acceptance.")


if __name__ == "__main__":
    main()
