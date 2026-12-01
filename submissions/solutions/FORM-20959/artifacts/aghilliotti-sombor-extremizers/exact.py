"""Exact Euler–Sombor extremal grammar at cyclomatic number one or two."""
from argparse import ArgumentParser
from dataclasses import dataclass, field
from functools import cache
from math import isqrt

FORMS = {1: (((0, 1),),), 2: (((0, 1), (0, 2)), ((0, 1), (2, 3)))}
ZERO = ()


@cache
def radical(a, b):
    value = a*a + a*b + b*b
    k = isqrt(value)
    while value % (k*k):
        k -= 1
    return ((value // (k*k), k),)


def coefficients_sum(*vectors):
    terms = {}
    for vector in vectors:
        for radicand, coefficient in vector:
            terms[radicand] = terms.get(radicand, 0) + coefficient
    return tuple(sorted((r, c) for r, c in terms.items() if c))


@cache
def sign(vector):
    if not vector:
        return 0
    scale = 1
    while True:
        lower = upper = 0
        for radicand, coeff in vector:
            square = radicand * scale * scale
            floor = isqrt(square)
            ceil = floor + (floor * floor != square)
            lower += coeff * (floor if coeff > 0 else ceil)
            upper += coeff * (ceil if coeff > 0 else floor)
        if lower > 0:
            return 1
        if upper < 0:
            return -1
        scale *= 16


def compare(left, right):
    return sign(coefficients_sum(left, tuple((r, -c) for r, c in right)))


def least(*values):
    return min((value for value in values if value is not None), default=None)


def plus(a, b):
    return None if a is None or b is None else a + b


def subsets(mask):
    subset = mask
    while True:
        yield subset
        if not subset:
            return
        subset = (subset - 1) & mask


@dataclass
class Optimum:
    cost: tuple
    choices: list = field(default_factory=list)


def update(table, key, candidate, choice, side):
    lower, upper = table.setdefault(key, [None, None])
    previous = (lower, upper)[side]
    if previous is None:
        table[key][side] = Optimum(candidate, [choice])
        return
    ordering = compare(candidate, previous.cost)
    if not ordering:
        previous.choices.append(choice)
    elif ordering == (-1, 1)[side]:
        table[key][side] = Optimum(candidate, [choice])


class Grammar:
    def __init__(self, edges):
        self.edges = edges
        self.mark_count = 1 + max(max(edge) for edge in edges)
        self.full = (1 << self.mark_count) - 1
        self.neighbors = [0] * self.mark_count
        for a, b in edges:
            self.neighbors[a] |= 1 << b
            self.neighbors[b] |= 1 << a
        self.tree = cache(self._tree)
        self.forest = cache(self._forest)

    def _tree(self, size, marks, has_parent):
        if marks.bit_count() > size:
            return {}
        table = {}
        for root in [-1] + [i for i in range(self.mark_count) if marks >> i & 1]:
            child_marks = marks if root < 0 else marks ^ (1 << root)
            near = 0 if root < 0 else self.neighbors[root]
            for nchildren in range(0 if size == 1 else 1, size):
                degree = nchildren + has_parent + near.bit_count()
                for (signature, ends), pair in self.forest(
                    size - 1, nchildren, child_marks, root, degree,
                ).items():
                    dom = []
                    for selected, (a, b, c, d) in enumerate(signature):
                        chosen_allowed = root < 0 or bool(selected >> root & 1)
                        absent_allowed = root < 0 or not bool(selected >> root & 1)
                        externally_covered = bool(near & selected)
                        dom.append((
                            plus(a, 1) if chosen_allowed else None,
                            (b if externally_covered else c) if absent_allowed else None,
                            d if absent_allowed and not externally_covered else None,
                        ))
                    if root >= 0:
                        ends = ends[:root] + (degree,) + ends[root + 1:]
                    key = (root, degree, tuple(dom), ends)
                    for side, opt in enumerate(pair):
                        update(table, key, opt.cost, (root, opt), side)
        return table

    def _forest(self, size, nchildren, marks, parent, degree):
        table = {}
        if not nchildren:
            if not size and not marks:
                return {
                    (((0, 0, None, 0),) * (self.full + 1), (-1,) * self.mark_count):
                    [Optimum(ZERO, [None]), Optimum(ZERO, [None])]
                }
            return table
        if size < nchildren or marks.bit_count() > size:
            return table
        forbidden = 0 if parent < 0 else self.neighbors[parent]
        for count in range(1, size - nchildren + 2):
            for used in subsets(marks):
                if used.bit_count() > count:
                    continue
                remainder = self.forest(size-count, nchildren-1, marks ^ used, parent, degree)
                if not remainder:
                    continue
                for (root, childdegree, childsig, childends), first in self.tree(count, used, 1).items():
                    if root >= 0 and forbidden >> root & 1:
                        continue
                    edge_cost = radical(degree, childdegree)
                    for (restsig, restends), rest in remainder.items():
                        dom = tuple((
                            plus(a, least(x, y, z)),
                            plus(b, least(x, y)),
                            least(plus(c, least(x, y)), plus(b, x)),
                            plus(d, y),
                        ) for (a, b, c, d), (x, y, z) in zip(restsig, childsig))
                        ends = tuple(max(a, b) for a, b in zip(restends, childends))
                        for side in (0, 1):
                            cost = coefficients_sum(first[side].cost, rest[side].cost, edge_cost)
                            update(table, (dom, ends), cost, (first[side], rest[side]), side)
        return table

    def top(self, size):
        table = {}
        for (_, _, signature, ends), pair in self.tree(size, self.full, 0).items():
            gamma = least(*(value for a, b, _ in signature for value in (a, b)))
            extras = coefficients_sum(*(radical(ends[a], ends[b]) for a, b in self.edges))
            for side, opt in enumerate(pair):
                update(table, gamma, coefficients_sum(opt.cost, extras), (self.edges, opt), side)
        return table


def all_optima(size, excess):
    table = {}
    if size < 3:
        return table
    for edges in FORMS[excess]:
        for gamma, pair in Grammar(edges).top(size).items():
            for side, opt in enumerate(pair):
                for choice in opt.choices:
                    update(table, gamma, opt.cost, choice, side)
    return table


def forest_shapes(opt):
    for choice in opt.choices:
        if choice is None:
            yield ()
        else:
            head, tail = choice
            for first in tree_shapes(head):
                for rest in forest_shapes(tail):
                    yield (first,) + rest


def tree_shapes(opt):
    for root, forest in opt.choices:
        for children in forest_shapes(forest):
            yield (root, children)


def graph_labels(opt) -> set:
    """All optimal labeled realizations in preorder, possibly isomorphic."""
    graphs = set()
    for added, exact_tree in opt.choices:
        for shape in tree_shapes(exact_tree):
            next_vertex = 0
            marked = {}
            edges = []

            def visit(subtree, parent=None):
                nonlocal next_vertex
                label, child_shapes = subtree
                vertex = next_vertex
                next_vertex += 1
                if label != -1:
                    marked[label] = vertex
                if parent is not None:
                    edges.append((parent, vertex))
                for child in child_shapes:
                    visit(child, vertex)

            visit(shape)
            edges.extend(tuple(sorted((marked[a], marked[b]))) for a, b in added)
            graphs.add(tuple(sorted(edges)))
    return graphs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("gamma", type=int)
    parser.add_argument("excess", type=int, choices=(1, 2))
    parser.add_argument("--graphs", action="store_true")
    args = parser.parse_args()
    answer = all_optima(args.n, args.excess).get(args.gamma)
    if answer is None:
        print("No graph has these parameters.")
        return
    for name, opt in zip(("Minimum", "Maximum"), answer):
        result = " + ".join(f"{coeff}*sqrt({r})" for r, coeff in opt.cost)
        print(name, result)
        if args.graphs:
            for graph in sorted(graph_labels(opt)):
                print(graph)


if __name__ == "__main__":
    main()
