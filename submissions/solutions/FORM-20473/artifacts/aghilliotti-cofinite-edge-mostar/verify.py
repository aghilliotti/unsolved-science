"""Replay exact shortest paths and edge Mostar indices for the four families."""
from collections import deque


class Graph:
    def __init__(self):
        self.neighbors = []
        self.edges = []

    def vertex(self):
        self.neighbors.append(set())
        return len(self.neighbors) - 1

    def edge(self, u, v):
        assert u != v and v not in self.neighbors[u]
        self.neighbors[u].add(v)
        self.neighbors[v].add(u)
        self.edges.append((u, v))

    def path(self, u, v, size):
        assert size >= 1
        for _ in range(size - 1):
            next_vertex = self.vertex()
            self.edge(u, next_vertex)
            u = next_vertex
        self.edge(u, v)

    def fan(self, size, u, v):
        middle = [self.vertex() for _ in range(size)]
        for m in middle:
            self.edge(u, m)
            self.edge(v, m)
        return middle

    def distances(self, source):
        distance = {source: 0}
        todo = deque([source])
        while todo:
            u = todo.popleft()
            for v in self.neighbors[u]:
                if v not in distance:
                    distance[v] = distance[u] + 1
                    todo.append(v)
        assert len(distance) == len(self.neighbors)
        return distance

    def index(self):
        distances = [self.distances(u) for u in range(len(self.neighbors))]
        closer = [[min(d[x], d[y]) for x, y in self.edges] for d in distances]
        return sum(abs(sum((a < b) - (a > b) for a, b in zip(closer[u], closer[v])))
                   for u, v in self.edges)


def even_chain(g, diamonds, add_chord):
    start = g.vertex()
    u = start
    for k in range(diamonds):
        v = g.vertex()
        x, y = g.fan(2, u, v)
        if add_chord and k == 0:
            g.edge(x, y)
        u = v
    return start, v


def even_graph(c, L, parity):
    g = Graph()
    diamonds = (c - 2) // 2
    a0, a1 = even_chain(g, diamonds, False)
    b0, b1 = even_chain(g, diamonds, True)
    g.path(a0, b0, L)
    g.path(a1, b1, L - parity)
    return g


def odd_graph(c, L, parity):
    g = Graph()
    p = (c - 1) // 2
    a0, a1, b0, b1 = [g.vertex() for _ in range(4)]
    x, y, *_ = g.fan(p, a0, a1)
    g.fan(p + 1, b0, b1)
    if parity:
        w = g.vertex()
        g.edge(a0, w)
        g.edge(x, w)
    else:
        g.edge(x, y)
    g.path(a0, b0, L)
    g.path(a1, b1, L - 2)
    return g


def verify():
    cases = 0
    for c in range(4, 25):
        for parity in (0, 1):
            family = odd_graph if c % 2 else even_graph
            previous = None
            for L in range(8, 17):
                g = family(c, L, parity)
                assert len(g.edges) - len(g.neighbors) + 1 == c
                actual = g.index()
                assert actual % 2 == parity, (c, L, parity, actual)
                if c % 2 == 0:
                    assert actual == 2 * L + 16 * ((c - 2) // 2) - 3 * parity
                if previous is not None:
                    assert actual == previous + 2
                previous = actual
                cases += 1
    print(f"Passed {cases} exact graph, rank, distance, parity and increment checks.")


if __name__ == "__main__":
    verify()
