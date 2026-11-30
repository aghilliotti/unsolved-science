#!/usr/bin/env python3
"""Polynomial algorithm for Xu's free-neighbor pairing parameter r(G)."""

from collections import Counter, deque


def maximum_matching(adjacency, vertices):
    """Edmonds' alternating forest algorithm with odd-blossom contraction."""
    labels = tuple(sorted(vertices))
    index = {vertex: i for i, vertex in enumerate(labels)}
    graph = [
        sorted(index[neighbor] for neighbor in adjacency[vertex] if neighbor in index)
        for vertex in labels
    ]
    size = len(labels)
    mate = [-1] * size

    def augment_from(root):
        predecessor = [-1] * size
        base = list(range(size))
        outer = {root}
        queue = deque([root])

        def common_base(left, right):
            ancestors = set()
            while True:
                left = base[left]
                ancestors.add(left)
                if mate[left] == -1:
                    break
                left = predecessor[mate[left]]
            while base[right] not in ancestors:
                right = predecessor[mate[base[right]]]
            return base[right]

        def trace_blossom(vertex, stem, opposite):
            while base[vertex] != stem:
                contracted.update((base[vertex], base[mate[vertex]]))
                predecessor[vertex] = opposite
                opposite = mate[vertex]
                vertex = predecessor[mate[vertex]]

        while queue:
            left = queue.popleft()
            for right in graph[left]:
                if base[left] == base[right] or mate[left] == right:
                    continue
                if right == root or (mate[right] != -1 and predecessor[mate[right]] != -1):
                    stem = common_base(left, right)
                    contracted = set()
                    trace_blossom(left, stem, right)
                    trace_blossom(right, stem, left)
                    for vertex in range(size):
                        if base[vertex] in contracted:
                            base[vertex] = stem
                            if vertex not in outer:
                                outer.add(vertex)
                                queue.append(vertex)
                elif predecessor[right] == -1:
                    predecessor[right] = left
                    if mate[right] == -1:
                        while right != -1:
                            left = predecessor[right]
                            next_right = mate[left]
                            mate[left] = right
                            mate[right] = left
                            right = next_right
                        return
                    partner = mate[right]
                    outer.add(partner)
                    queue.append(partner)

    for root in range(size):
        if mate[root] == -1:
            augment_from(root)
    return [(labels[left], labels[right]) for left, right in enumerate(mate) if left < right]


def components(adjacency, vertices):
    """Return the connected components of the induced subgraph."""
    unseen = set(vertices)
    result = []
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        component = {root}
        frontier = [root]
        while frontier:
            new = adjacency[frontier.pop()] & unseen
            unseen.difference_update(new)
            component.update(new)
            frontier.extend(sorted(new))
        result.append(frozenset(component))
    return result


def flow_selection(options, separator, deficiency, limit):
    """Select one allowed destination for each component, or return None."""
    source = ("source",)
    sink = ("sink",)
    collector = ("collector",)
    residual = {source: {}, sink: {}, collector: {}}
    chosen_edges = []

    def insert(start, end, capacity):
        residual.setdefault(start, {})[end] = capacity
        residual.setdefault(end, {})[start] = 0

    for i, choices in enumerate(options):
        node = ("component", i)
        insert(source, node, 1)
        for choice in choices:
            insert(node, choice, 1)
            chosen_edges.append((node, choice))
    for vertex in separator:
        insert(("separator", vertex), sink, 1)
    for label in {choice for choices in options for choice in choices if choice[0] != "separator"}:
        insert(label, collector, limit)
    insert(collector, sink, deficiency)

    for _ in options:
        predecessor = {source: None}
        queue = deque([source])
        while queue and sink not in predecessor:
            start = queue.popleft()
            for end, remaining in residual[start].items():
                if remaining and end not in predecessor:
                    predecessor[end] = start
                    queue.append(end)
        if sink not in predecessor:
            return None
        end = sink
        while end != source:
            start = predecessor[end]
            residual[start][end] -= 1
            residual[end][start] += 1
            end = start

    return {node[1]: choice for node, choice in chosen_edges if residual[node][choice] == 0}


def free_profiles(adjacency, matching):
    """Compute the source's profile by testing the two ends of every edge."""
    covered = {v for edge in matching for v in edge}
    return {
        vertex: frozenset(
            next(iter(neighbors))
            for left, right in matching
            if len(neighbors := adjacency[vertex] & {left, right}) == 1
        )
        for vertex in adjacency.keys() - covered
    }


def maximum_pairing(profiles):
    """Pair exposed vertices of different profiles in maximum cardinality."""
    groups = {}
    for vertex, profile in profiles.items():
        groups.setdefault(profile, []).append(vertex)
    if not groups:
        return []
    classes = sorted(groups.values(), key=len, reverse=True)
    order = [vertex for group in classes for vertex in group]
    midpoint = (len(order) + 1) // 2
    if len(classes[0]) > midpoint:
        return list(zip(classes[0], order[len(classes[0]):]))
    return list(zip(order[:len(order) // 2], order[midpoint:]))


def solve(adjacency):
    """Return (r(G), a maximizing maximum matching, disjoint corresponding pairs)."""
    vertices = frozenset(adjacency)
    matching = maximum_matching(adjacency, vertices)
    deficiency = len(vertices) - 2 * len(matching)
    if deficiency < 2:
        return 0, matching, []

    exposed = {
        vertex
        for vertex in vertices
        if len(maximum_matching(adjacency, vertices - {vertex})) == len(matching)
    }
    separator = frozenset(
        neighbor
        for vertex in exposed
        for neighbor in adjacency[vertex] - exposed
    )
    options = []
    for i, component in enumerate(components(adjacency, exposed)):
        choices = {}
        for vertex in sorted(component):
            for neighbor in sorted(adjacency[vertex] & separator):
                choices.setdefault(("separator", neighbor), vertex)

        private_witness = None
        for vertex in sorted(component):
            neighbors = adjacency[vertex] & component
            others = component - neighbors - {vertex}
            for left in sorted(neighbors):
                for right in sorted(adjacency[left] & others):
                    rest = maximum_matching(adjacency, component - {vertex, left, right})
                    if 2 * len(rest) == len(component) - 3:
                        private_witness = [(left, right), *rest]
                        break
                if private_witness is not None:
                    break
            if private_witness is not None:
                break

        if private_witness is None:
            for vertex in sorted(component):
                label = ("shared", tuple(sorted(adjacency[vertex] & separator)))
                choices.setdefault(label, vertex)
        else:
            choices[("private", i)] = private_witness
        options.append((component, choices))

    destinations = [tuple(choices) for _, choices in options]
    lower, upper = 1, deficiency
    while lower < upper:
        middle = (lower + upper) // 2
        if flow_selection(destinations, separator, deficiency, middle) is None:
            lower = middle + 1
        else:
            upper = middle
    assignment = flow_selection(destinations, separator, deficiency, lower)
    assert assignment is not None, "Gallai–Edmonds assignment must exist"
    matching = maximum_matching(adjacency, vertices - exposed - separator)
    for i, (component, choices) in enumerate(options):
        choice = assignment[i]
        witness = choices[choice]
        if choice[0] == "private":
            matching.extend(witness)
        else:
            matching.extend(maximum_matching(adjacency, component - {witness}))
            if choice[0] == "separator":
                matching.append((choice[1], witness))
    profiles = free_profiles(adjacency, matching)
    pairs = maximum_pairing(profiles)
    assert max(Counter(profiles.values()).values()) == lower
    assert len(pairs) == min(deficiency // 2, deficiency - lower)
    return len(pairs), matching, pairs


def graph_from_edges(order, edges):
    adjacency = {vertex: set() for vertex in range(order)}
    for left, right in edges:
        if left == right or left not in adjacency or right not in adjacency:
            raise ValueError("expected an edge between two distinct vertices")
        adjacency[left].add(right)
        adjacency[right].add(left)
    return adjacency


if __name__ == "__main__":
    import json
    import sys

    data = json.load(sys.stdin)
    value, matching, pairs = solve(graph_from_edges(data["order"], data["edges"]))
    print(json.dumps({"r": value, "maximum_matching": matching, "exposed_pairs": pairs}))
