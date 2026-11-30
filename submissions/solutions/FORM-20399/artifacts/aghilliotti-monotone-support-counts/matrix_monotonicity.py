#!/usr/bin/env python3
"""Structural recognition of monotone support counts of nonnegative matrix powers."""
from collections import defaultdict, deque
from fractions import Fraction
from math import gcd, lcm


def destinations(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def multiply(left, right):
    product = []
    for row in left:
        reached = 0
        for j in destinations(row):
            reached |= right[j]
        product.append(reached)
    return tuple(product)


def power(base, k):
    if k < 0:
        raise ValueError("negative walk length")
    result = tuple(1 << i for i in range(len(base)))
    while k:
        if k & 1:
            result = multiply(result, base)
        k >>= 1
        if k:
            base = multiply(base, base)
    return result


def sizes(matrix):
    return sum(row.bit_count() for row in matrix)


def from_edges(n, edges):
    if n < 0:
        raise ValueError("negative graph order")
    rows = [0] * n
    for i, j in edges:
        if not 0 <= i < n or not 0 <= j < n:
            raise ValueError("invalid vertex")
        rows[i] |= 1 << j
    return tuple(rows)


def transpose(matrix):
    return from_edges(len(matrix), ((j, i) for i, row in enumerate(matrix)
                                    for j in destinations(row)))


def distance(graph, vertex, allowed):
    result = {vertex: 0}
    pending = deque([vertex])
    while pending:
        u = pending.popleft()
        for v in destinations(graph[u] & allowed):
            if v not in result:
                result[v] = result[u] + 1
                pending.append(v)
    return result


def anchors(graph, reverse):
    n = len(graph)
    universe = (1 << n) - 1
    unassigned = universe
    while unassigned:
        vertex = (unassigned & -unassigned).bit_length() - 1
        a = distance(graph, vertex, universe)
        b = distance(reverse, vertex, universe)
        component = a.keys() & b.keys()
        one_component = sum(1 << i for i in component)
        unassigned ^= one_component
        period = 0
        for u in component:
            period = gcd(period, a[u] + b[u])
            for v in destinations(graph[u] & one_component):
                period = gcd(period, a[u] + 1 + b[v])
        if period:
            yield vertex, period


def residue_reach(graph, vertex, modulus):
    """Reachable lengths modulo modulus from vertex to each vertex, allowing zero."""
    residues = [set() for _ in graph]
    residues[vertex].add(0)
    pending = deque([(vertex, 0)])
    while pending:
        u, residue = pending.popleft()
        residue = (residue + 1) % modulus
        for v in destinations(graph[u]):
            if residue not in residues[v]:
                residues[v].add(residue)
                pending.append((v, residue))
    return residues


def pair_congruences(graph):
    """For each ordered pair, a union valid from max(1,6*n^2) onward."""
    n = len(graph)
    reverse = transpose(graph)
    result = [set() for _ in range(n * n)]
    for vertex, d in anchors(graph, reverse):
        backward = residue_reach(reverse, vertex, d)
        forward = residue_reach(graph, vertex, d)
        for i, prefix in enumerate(backward):
            for j, suffix in enumerate(forward):
                result[i*n + j].update(((a+b) % d, d) for a in prefix for b in suffix)
    return result


def intersect(first, second):
    """Intersect two residue classes by generalized CRT."""
    a, d = first
    b, e = second
    g = gcd(d, e)
    if (b - a) % g:
        return None
    modulus = lcm(d, e)
    coordinate = ((b-a)//g) * pow(d//g, -1, e//g) % (e//g)
    return (a + d * coordinate) % modulus, modulus


def union_weights(classes):
    """Signed representation of the indicator of a union of residue classes."""
    weights = {}
    for cls in sorted(classes, key=lambda x: (x[1], x[0])):
        increments = defaultdict(int, {cls: 1})
        for term, coefficient in weights.items():
            common = intersect(cls, term)
            if common is not None:
                increments[common] -= coefficient
        for term, delta in increments.items():
            weights[term] = weights.get(term, 0) + delta
            if not weights[term]:
                del weights[term]
    return weights


def centered_second_moment(graph, center):
    """Mean squared deviation of the eventual count from center."""
    weights = defaultdict(int, {(0, 1): -center})
    for classes in pair_congruences(graph):
        for term, coefficient in union_weights(classes).items():
            weights[term] += coefficient
    active = [(term, w) for term, w in weights.items() if w]
    result = Fraction(0)
    for i, (first, a) in enumerate(active):
        result += Fraction(a*a, first[1])
        for second, b in active[:i]:
            common = intersect(first, second)
            if common is not None:
                result += Fraction(2*a*b, common[1])
    return result


def recognize(graph, increasing=True):
    """Return whether f(A^k), k>=1, has the chosen weak monotonicity."""
    n = len(graph)
    if not all(isinstance(row, int) and 0 <= row < 1 << n for row in graph):
        raise ValueError("expected a square Boolean adjacency represented by row masks")
    threshold = max(1, 6 * n * n)
    a = graph
    last = sizes(a)
    for _ in range(1, threshold):
        a = multiply(a, graph)
        current = sizes(a)
        if (last > current if increasing else last < current):
            return False
        last = current
    return centered_second_moment(graph, last) == 0


def congruence_gadget(classes, first_present=False):
    """One cycle per modulus. Only the number of source-to-sink walks can affect support counts."""
    groups = defaultdict(set)
    for residue, modulus in classes:
        if modulus < 1:
            raise ValueError("nonpositive modulus")
        groups[modulus].add(residue % modulus)
    edges = [(0, 1)] if first_present else []
    offset = 2
    for modulus, residues in sorted(groups.items()):
        edges.extend((offset + j, offset + (j+1) % modulus) for j in range(modulus))
        edges.extend((0, offset + (-residue) % modulus) for residue in sorted(residues))
        edges.append((offset, 1))
        offset += modulus
    return from_edges(offset, edges)


def first_primes(number):
    if number < 0:
        raise ValueError("negative prime count")
    primes = []
    x = 2
    while len(primes) < number:
        if all(x % p for p in primes if p*p <= x):
            primes.append(x)
        x += 1
    return primes


def unsat_classes(number, formula):
    """Covered integers encode non-assignments or falsify at least one clause."""
    # Two free variables preserve satisfiability and guarantee an inadmissible residue.
    primes = first_primes(number + 2)
    classes = {(r, p) for p in primes for r in range(2, p)}
    for clause in formula:
        required = {}
        inconsistent = False
        for literal in clause:
            if not 1 <= abs(literal) <= number:
                raise ValueError("invalid variable")
            variable, value = abs(literal)-1, int(literal < 0)
            inconsistent |= variable in required and required[variable] != value
            required[variable] = value
        if not inconsistent:
            cls = (0, 1)
            for i, value in required.items():
                cls = intersect(cls, (value, primes[i]))
            classes.add(cls)
    return classes
