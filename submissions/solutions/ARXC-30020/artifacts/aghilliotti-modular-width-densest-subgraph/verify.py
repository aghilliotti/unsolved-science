"""Exact replay of the cardinality reduction using a compact module representation."""

from bisect import bisect_right
from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement, pairwise, product
from math import comb
from random import Random


def brute_module_profile(core, lengths):
    n = core + len(lengths)
    edges = list(combinations(range(core), 2))
    edges += [(i, core + j) for j, length in enumerate(lengths) for i in range(length)]
    profile = [0] * (n + 1)
    for selected in range(1 << n):
        size = selected.bit_count()
        count = sum((selected >> i) & (selected >> j) & 1 for i, j in edges)
        profile[size] = max(profile[size], count)
    return profile


def check_modules():
    checks = 0
    for core in range(1, 6):
        for leaf_count in range(5):
            for lengths in combinations_with_replacement(range(core + 1), leaf_count):
                descending = sorted(lengths, reverse=True)
                expected = [comb(k, 2) if k <= core else comb(core, 2) + sum(descending[:k-core])
                            for k in range(core + leaf_count + 1)]
                assert brute_module_profile(core, lengths) == expected
                checks += 1
    return checks


def regular_completion(order, edges):
    degree = [0] * order
    for i, j in edges:
        degree[i] += 1
        degree[j] += 1
    max_degree = max(degree)
    copies = 2 * max_degree + 2
    enlarged = {(u + a * order, v + a * order)
                for a in range(copies) for u, v in edges}
    for i, old in enumerate(degree):
        deficit = max_degree - old
        for a in range(copies):
            for delta in range(1, deficit // 2 + 1):
                b = (a + delta) % copies
                enlarged.add(tuple(sorted((i + a * order, i + b * order))))
            if deficit % 2:
                b = (a + max_degree + 1) % copies
                enlarged.add(tuple(sorted((i + a * order, i + b * order))))
    new_order = order * copies
    new_degree = [0] * new_order
    for i, j in enlarged:
        assert 0 <= i < j < new_order
        new_degree[i] += 1
        new_degree[j] += 1
    assert new_degree == [max_degree] * new_order
    assert {(i, j) for i, j in enlarged if j < order} == edges
    return new_order, max_degree, enlarged


@dataclass
class Module:
    core: int
    occurrence: int
    targets: int
    knots: tuple[int, ...]
    slopes: tuple[int, ...]

    def doubled_quadratic(self, y):
        return (2 * comb(self.core, 2) + (self.core + 2 * self.targets) * y
                - (self.occurrence - 1) * y * y)

    def profile(self, y):
        if y < 0:
            return comb(self.core + y, 2)
        index = bisect_right(self.knots, y) - 1
        value = self.doubled_quadratic(self.knots[index]) // 2
        if y > self.knots[index]:
            value += (y - self.knots[index]) * self.slopes[index]
        return value


@dataclass
class ReducedInstance:
    modules: list[Module]
    equations: list[tuple[tuple[int, ...], int]]
    forbidden_pairs: set[tuple[int, int]]
    dummy_pairs: set[tuple[int, int]]
    total: int
    leaf_cap: int
    threshold: int

    def score(self, y):
        assert sum(y) == self.total
        counts = [self.modules[0].core + t for t in y]
        assert all(0 <= self.modules[i].core + t and t <= self.modules[i].knots[-1]
                   for i, t in enumerate(y))
        local = sum(module.profile(t) for module, t in zip(self.modules, y))
        original = comb(sum(counts), 2) - sum(comb(x, 2) for x in counts)
        cross = original - sum(counts[i] * counts[j] for i, j in self.forbidden_pairs)
        return local + cross

    def check_identity(self, y):
        score = self.score(y)
        squared = sum((sum(y[i] for i in group) - target)**2
                      for group, target in self.equations)
        slack = [module.doubled_quadratic(t) - 2 * module.profile(t)
                 for module, t in zip(self.modules, y)]
        for t, gap in zip(y, slack):
            assert gap >= 0 if t >= 0 else gap > 2*self.leaf_cap * abs(t)
        dummy = sum(y[i] * y[j] for i, j in self.dummy_pairs)
        assert -dummy <= self.leaf_cap * sum(-t for t in y if t < 0)
        assert 2 * score == 2 * self.threshold - squared - sum(slack) - 2 * dummy
        assert (score >= self.threshold) == (squared == 0 and all(gap == 0 for gap in slack))
        return score


def construct(initial_domains, initial_equations):
    assert all(values and all(value >= 2 and value % 2 == 0 for value in values)
               for values in initial_domains)
    original_variables = len(initial_domains)
    equations = list(initial_equations)
    upper = [max(values) for values in initial_domains]
    for i, maximum in enumerate(upper):
        equations.append(((i, original_variables + i), maximum))
    order = 2 * original_variables
    base_pairs = set()
    occurrences = [0] * order
    targets = [0] * order
    for group, target in equations:
        for i in group:
            occurrences[i] += 1
            targets[i] += target
        for pair in combinations(sorted(group), 2):
            assert pair not in base_pairs
            base_pairs.add(pair)
    m, degree, enlarged = regular_completion(order, base_pairs)
    p = sum(2 * cap - 2 for cap in upper)
    total = sum(upper)
    c = 2 * (1 + max(targets) + (max(occurrences) + 2) * (p + 1))
    all_knots = [(0, *sorted(set(values))) for values in initial_domains]
    all_knots += [tuple(sorted({0, cap - 2})) for cap in upper]
    modules = []
    for indices, count, target in zip(all_knots, occurrences, targets):
        module = Module(c, count, target, indices, ())
        slopes = []
        for a, b in zip(indices, indices[1:]):
            delta = module.doubled_quadratic(b) - module.doubled_quadratic(a)
            assert delta % (2 * (b-a)) == 0
            slopes.append(delta // (2 * (b-a)))
        assert all(0 <= d <= c for d in slopes) and slopes == sorted(slopes, reverse=True)
        module.slopes = tuple(slopes)
        modules.append(module)
    modules += [Module(c, 0, 0, (0,), ())] * (m - order)
    quotient_edges = comb(m, 2) - len(enlarged)
    threshold = (m * comb(c, 2) + quotient_edges * c*c + c * (m-1-degree) * total
                 + c//2 * total + (total*total + sum(rhs*rhs for _, rhs in equations))//2)
    return ReducedInstance(modules, equations, enlarged, enlarged - base_pairs, total, p, threshold)


def check_grid(groups, edges, rng):
    h = len(groups)
    n = sum(map(len, groups))
    radix = n + 1
    target = 2 * (n + radix*n + 1)
    domains = [tuple(2*u for u in part) for part in groups]
    domains += [tuple(2*radix*v for v in part) for part in groups]
    equations = []
    for i, j in product(range(h), repeat=2):
        domain = tuple(target - 2*u - 2*radix*v for u, v in product(groups[i], groups[j])
                       if (u == v if i == j else tuple(sorted((u, v))) in edges))
        if not domain:
            return False, 0
        equations.append(((i, h+j, len(domains)), target))
        domains.append(domain)
    inst = construct(domains, equations)
    originals = len(domains)
    maxima = [max(domain) for domain in domains]
    dummy_count = len(inst.modules) - 2 * originals
    accepted = False
    checks = 0
    for row_picks, column_picks in product(product(*groups), repeat=2):
        y = [2*u for u in row_picks] + [2*radix*v for v in column_picks]
        y += [target-2*u-2*radix*v for u, v in product(row_picks, column_picks)]
        if not all(2 <= t <= cap for t, cap in zip(y, maxima)):
            continue
        complement = [cap - t for t, cap in zip(y, maxima)]
        valid = all(t in domain for t, domain in zip(y, domains))
        assert (inst.check_identity(y + complement + [0]*dummy_count) == inst.threshold) == valid
        accepted |= valid
        checks += 1
    y = maxima + [0]*(len(inst.modules)-originals)
    for step in range(40):
        i, j = rng.sample(range(len(y)), 2)
        room = inst.modules[j].knots[-1] - y[j]
        movable = min(3, room, inst.modules[i].core + y[i])
        if movable > 0:
            amount = rng.randint(1, movable)
            y[i] -= amount
            y[j] += amount
        if step == 0:
            # A negative dummy on an added J-edge with positive real neighbor.
            src, dst = next((b, a) for a, b in inst.dummy_pairs
                            if a < originals and b >= 2*originals)
            compensate = next(a for a in range(originals, 2*originals)
                              if inst.modules[a].knots[-1] > y[a])
            y[src] -= 1
            y[compensate] += 1
            assert y[dst] > 0
        inst.check_identity(y)
        checks += 1
    return accepted, checks



def compatible_tuple_exists(constraints, fixed):
    if not constraints:
        return True
    names, table = constraints[0]
    for row in table:
        proposal = dict(zip(names, row))
        if all(var not in fixed or fixed[var] == value for var, value in proposal.items()):
            if compatible_tuple_exists(constraints[1:], fixed | proposal):
                return True
    return False


def check_node_profiles():
    profiles = []
    children = ((2, ()), (1, (1,)), (2, (0,)))
    sizes = [core + len(lengths) for core, lengths in children]
    for core, lengths in children:
        profiles.append(brute_module_profile(core, lengths))
    n = sum(sizes)
    child_edges = []
    for start, (core, lengths) in zip((0, sizes[0], sum(sizes[:2])), children):
        child_edges.extend(combinations(range(start, start + core), 2))
        child_edges.extend((v, start + core + j) for j, b in enumerate(lengths)
                           for v in range(start, start+b))
    starts = (0, sizes[0], sum(sizes[:2]))
    quotient_pairs = tuple(combinations(range(3), 2))
    count_vars = tuple(f'a{i}' for i in range(3))
    count_bounds = tuple(range(size+1) for size in sizes)
    checks = 0
    for mask in range(8):
        cross = [edge for i, edge in enumerate(quotient_pairs) if (mask >> i) & 1]
        graph_edges = child_edges + [edge for i, j in cross
                                    for edge in product(range(starts[i], starts[i]+sizes[i]),
                                                        range(starts[j], starts[j]+sizes[j]))]
        actual = [0] * (n+1)
        for subset in range(1 << n):
            score = sum((subset >> i) & (subset >> j) & 1 for i, j in graph_edges)
            size = subset.bit_count()
            actual[size] = max(actual[size], score)
        initial = []
        for i, var in enumerate(count_vars):
            initial.append(((var, f'd{i}'), [(a, profiles[i][a]) for a in count_bounds[i]]))
        summands = [f'd{i}' for i in range(3)]
        for e, (i, j) in enumerate(cross):
            name = f'e{e}'
            initial.append(((count_vars[i], count_vars[j], name),
                            [(a, b, a*b) for a in count_bounds[i] for b in count_bounds[j]]))
            summands.append(name)
        for variable_list, prefix, bound in ((count_vars, 'count', n), (summands, 'score', comb(n,2))):
            labels = [f'{prefix}{i}' for i in range(len(variable_list)+1)]
            triples = [(a, b, a+b) for a in range(bound+1) for b in range(bound+1-a)]
            for var, (left, right) in zip(variable_list, pairwise(labels)):
                initial.append(((left, var, right), triples))
        for k, optimum in enumerate(actual):
            for ambition in {max(0, optimum-1), optimum, optimum+1}:
                lower_bound = [(x,) for x in range(ambition, comb(n,2)+1)]
                constraints = initial + [((f'score{len(summands)}',), lower_bound)]
                fixed = {'count0': 0, 'score0': 0, f'count{len(count_vars)}': k}
                assert compatible_tuple_exists(constraints, fixed) == (ambition <= optimum)
                checks += 1
    return checks

def main():
    profiles = check_modules()
    rng = Random(10032026)
    graphs = vectors = 0
    for h in (2, 3):
        groups = [tuple(range(2*i+1, 2*i+3)) for i in range(h)]
        possible = [(u, v) for a, b in combinations(groups, 2) for u, v in product(a, b)]
        masks = range(1 << len(possible)) if h == 2 else [rng.randrange(1 << len(possible)) for _ in range(72)]
        for mask in masks:
            edges = {edge for j, edge in enumerate(possible) if (mask >> j) & 1}
            clique = any(all(pair in edges for pair in combinations(picks, 2)) for picks in product(*groups))
            detected, checks = check_grid(groups, edges, rng)
            assert clique == detected
            vectors += checks
            graphs += 1
    node_tests = check_node_profiles()
    print(f'{profiles} threshold profiles, {graphs} grid instances and {vectors} exact objective identities passed.')
    print(f'{node_tests} quotient-profile CSP decisions matched brute force.')


if __name__ == '__main__':
    main()
