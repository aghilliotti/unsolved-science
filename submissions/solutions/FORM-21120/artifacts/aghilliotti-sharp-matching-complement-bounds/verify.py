"""Exact small-order census and constructive sharpness checks."""
from collections import defaultdict
from itertools import combinations

KINDS = (
    "ordinary", "induced", "unique", "connected", "isolate-free", "disconnected",
    "acyclic", "independent", "bipartite", "vertex-irredundant", "edge-irredundant",
    "open-neighborhood", "closed-neighborhood",
)


def edge(u, v):
    return (u, v) if u < v else (v, u)


def pairs(vertices):
    return tuple(zip(vertices[::2], vertices[1::2]))


def perfect_matchings(vertices, edges):
    if not vertices:
        yield ()
        return
    v = min(vertices, key=lambda u: sum(edge(w, u) in edges for w in vertices if w != u))
    for w in vertices - {v}:
        e = edge(v, w)
        if e in edges:
            for matching in perfect_matchings(vertices - {v, w}, edges):
                yield (e, *matching)


def all_matchings(vertices):
    if not vertices:
        yield ()
        return
    u, *tail = vertices
    yield from all_matchings(tail)
    for i, v in enumerate(tail):
        for completion in all_matchings(tail[:i] + tail[i+1:]):
            yield ((u, v), *completion)


def check_kind(kind, order, edges, matching):
    if not matching:
        return False
    if not set(matching) <= edges:
        return False
    k = len(matching)
    used = {v for e in matching for v in e}
    if len(used) != 2*k:
        return False
    if kind == "ordinary":
        return True
    if kind == "induced":
        return sum(e in edges for e in combinations(sorted(used), 2)) == k
    if kind == "unique":
        return sum(1 for _, _ in zip(range(2), perfect_matchings(used, edges))) == 1
    if kind in {"connected", "isolate-free", "disconnected", "acyclic", "bipartite"}:
        rest = set(used)
        sizes = []
        bipartite = True
        while rest:
            start = rest.pop()
            side = {start: 0}
            visited = [start]
            for v in visited:
                for w in used - {v}:
                    if edge(v, w) not in edges:
                        continue
                    if w in side:
                        bipartite &= side[v] != side[w]
                    else:
                        side[w] = 1 - side[v]
                        visited.append(w)
                        rest.remove(w)
            sizes.append(len(visited))
        if kind == "connected":
            return len(sizes) == 1
        if kind == "disconnected":
            return k == 1 or len(sizes) > 1
        if kind == "isolate-free":
            return k == 1 or min(sizes) > 2
        if kind == "acyclic":
            return sum(e in edges for e in combinations(sorted(used), 2)) == len(used) - len(sizes)
        return bipartite
    if kind == "independent":
        def select(index, chosen):
            if index == k:
                return True
            return any(select(index+1, (*chosen, v)) for v in matching[index]
                       if all(edge(v, u) not in edges for u in chosen))
        return select(0, ())
    if kind in {"vertex-irredundant", "edge-irredundant"}:
        outside = set(range(order)) - used
        witness_count = []
        for v in outside:
            neighborhood = {u for u in used if edge(v, u) in edges}
            if kind == "edge-irredundant" or len(neighborhood) == 1:
                witness_count.append(neighborhood)
        covered = set().union(*witness_count)
        return all(u in covered or v in covered for u, v in matching)
    for v in range(order):
        neighborhood = {u for u in used if u != v and edge(u, v) in edges}
        if kind == "closed-neighborhood":
            neighborhood.add(v)
        if sum(u in neighborhood and w in neighborhood for u,w in matching) > 1:
            return False
    return True


def optima(kind, n):
    m, q, k, a = n//2, (n-1)//2, (n+2)//4, n//3
    if n < 2:
        return 0, 0, 0
    if n <= 3:
        if "irredundant" in kind:
            if n == 2:
                return 0, 0, 0
            return int(kind == "edge-irredundant"), 1, 0
        return (1, 1, 0) if n == 2 else (1, 2, 1)
    if kind in {"ordinary", "connected", "isolate-free"}:
        return m, 2*m, m*m
    if kind in {"unique", "independent", "open-neighborhood", "closed-neighborhood"}:
        minimum = 2 if kind == "open-neighborhood" and n == 4 else 1
        return minimum, 2*m, m*m
    if kind == "induced":
        return 1, m+1, (m+1)**2//4
    if kind in {"acyclic", "bipartite"}:
        return 1, m+2, (m+2)**2//4
    if kind == "disconnected":
        return 1, 2*m-1, m*(m-1)
    if kind == "edge-irredundant":
        return q, 2*q, q*q
    return (0, max(2*k, a+(n-a)//3),
            max(k*k, max(r*min(r,(n-r)//3) for r in range(1,a+1))))


def census():
    checked = 0
    for n in range(6):
        possible = list(combinations(range(n), 2))
        universe = set(possible)
        matchings = sorted(all_matchings(list(range(n))), key=len, reverse=True)
        table = defaultdict(list)
        for encoded in range(1 << len(possible)):
            edges = {e for j, e in enumerate(possible) if encoded >> j & 1}
            for kind in KINDS:
                table[kind].append(next((len(m) for m in matchings if check_kind(kind,n,edges,m)), 0))
            checked += 1
        for kind in KINDS:
            sums = [a+b for a,b in zip(table[kind], reversed(table[kind]))]
            products = [a*b for a,b in zip(table[kind], reversed(table[kind]))]
            assert (min(sums), max(sums), max(products)) == optima(kind,n), (kind,n)
            assert min(products) == 0
    print(f"Checked sharp sums/products on all {checked} labeled graphs of orders 0–5.")


def vertex_unbalanced(n, a, b):
    x = list(range(a))
    y = list(range(a, a+b))
    w = list(range(a+b, a+3*b))
    u = set(range(a, 3*a))
    blue_matching = pairs(w)
    assigned_blue = set(blue_matching) | {edge(v,p[0]) for v,p in zip(y,blue_matching)}
    red_available = set(combinations(sorted(u),2)) - assigned_blue
    red_matching = next(perfect_matchings(u, red_available))
    red = set(red_matching) | {edge(v,t) for v in y for t in w if edge(v,t) not in assigned_blue}
    red |= {edge(v,p[0]) for v,p in zip(x,red_matching)}
    return red, red_matching, blue_matching


def vertex_balanced(k):
    x = list(range(k))
    y = list(range(k,2*k))
    r = list(range(2*k,4*k-2))
    red_matching = ((y[0],r[0]), (y[1],r[1]), *pairs(r[2:]))
    if k == 3:
        blue_matching = ((x[0],r[2]), (x[1],r[3]), *pairs(r[:2]))
    else:
        remaining = r[2:]
        shifted = remaining[1:] + remaining[:1]
        blue_matching = ((x[0],r[0]), (x[1],r[1]), *(edge(u,v) for u,v in pairs(shifted)))
    red = set(red_matching) | {(x[0],y[0]), (x[1],y[1])}
    red |= {edge(v,t) for v in y[:2] for t in r}
    red |= {edge(v,p[0]) for v,p in zip(x[2:], red_matching[2:])}
    for witness, matching_edge in zip(y[2:], blue_matching[2:]):
        target = matching_edge[0]
        red |= {edge(witness,t) for t in (x[:2]+r) if t != target}
    return red, red_matching, blue_matching


def assert_extremal(n, kind, red, red_matching, blue_matching, sum_or_product):
    universe = set(combinations(range(n), 2))
    assert check_kind(kind,n,red,red_matching), (n,kind,"red",red_matching)
    assert check_kind(kind,n,universe-red,blue_matching), (n,kind,"blue",blue_matching)
    size_a, size_b = len(red_matching),len(blue_matching)
    _, sum_value, prod_value = optima(kind,n)
    if sum_or_product in ("sum","both"):
        assert size_a+size_b == sum_value
    if sum_or_product in ("product","both"):
        assert size_a*size_b == prod_value


def constructions():
    for n in range(6, 61):
        m = n//2
        core = list(range(2*m))
        path = set(zip(core,core[1:]))
        red = pairs(core)
        blue = tuple((i,i+m) for i in range(m))
        for kind in ("ordinary","connected","isolate-free"):
            assert_extremal(n,kind,path,red,blue,"both")

        a, b = (m+1)//2, (m+2)//2
        red = pairs(list(range(2*a)))
        W = [0,1,*range(2*a,2*m)]
        blue = ((0,W[2]),(1,W[3]),*pairs(W[4:]))
        g = set(red) | (set(combinations(sorted(W),2))-set(blue))
        assert_extremal(n,"induced",g,red,blue,"both")

        a, b = (m+2)//2, (m+3)//2
        red = pairs(list(range(2*a)))
        W = [0,1,2,3,*range(2*a,2*m)]
        blue = ((0,2),(1,3),*pairs(W[4:]))
        complement_W = set(blue) | {(0,3)}
        g = set(red) | {(1,2)} | (set(combinations(sorted(W),2))-complement_W)
        for kind in ("acyclic","bipartite"):
            assert_extremal(n,kind,g,red,blue,"both")

        v = 4 if m%2==0 else 6
        g = {(0,1),(1,2),(2,3)} if v == 4 else {(0,1),(0,2),(0,3),(0,5),(1,2),(1,4),(2,3)}
        for offset in range(v,2*m,4):
            g |= {(offset,offset+1),(offset+1,offset+2),(offset+2,offset+3)}
            g |= {(j,k) for j in range(offset) for k in (offset+1,offset+2)}
        red = next(perfect_matchings(set(core),g))
        blue = next(perfect_matchings(set(core),set(combinations(core,2))-g))
        assert_extremal(n,"unique",g,red,blue,"both")

        X,Y = core[:m],core[m:]
        cross = set(zip(X,Y))
        shifted = tuple(zip(X,Y[1:]+Y[:1]))
        g = set(combinations(X,2)) | cross
        assert_extremal(n,"independent",g,tuple(cross),shifted,"both")
        g = {(u,v) for u in X for v in range(m,n)}-cross
        for kind in ("open-neighborhood","closed-neighborhood"):
            assert_extremal(n,kind,g,shifted,tuple(cross),"both")

        C = list(range(4,2*m))
        red_in_C = pairs(C)
        g = {(0,1)} | {(u,v) for u in (2,3) for v in C}
        if len(C) > 2:
            g |= set(red_in_C)
        rotated = C[1:]+C[:1] if len(C)>2 else C
        red = ((0,1),(2,C[0]),(3,C[1]),*red_in_C[1:])
        blue = ((2,3),*(edge(u,v) for u,v in pairs(rotated)))
        assert_extremal(n,"disconnected",g,red,blue,"both")

        q = (n-1)//2
        X,Y = list(range(1,q+1)),list(range(q+1,2*q+1))
        red = tuple(zip(X,Y))
        blue = tuple(zip(X,Y[1:]+Y[:1]))
        g = set(red) | {(0,v) for v in X}
        assert_extremal(n,"edge-irredundant",g,red,blue,"both")

        k,a = (n+2)//4,n//3
        max_sum_pair = a,(n-a)//3
        max_prod_pair = max(((r,min(r,(n-r)//3)) for r in range(1,a+1)),key=lambda p:p[0]*p[1])
        for label, pair in (("sum",max_sum_pair),("product",max_prod_pair)):
            if (label=="sum" and sum(pair)<=2*k) or (label=="product" and pair[0]*pair[1]<=k*k):
                g,red,blue = vertex_balanced(k)
            else:
                g,red,blue = vertex_unbalanced(n,*pair)
            assert_extremal(n,"vertex-irredundant",g,red,blue,label)
    print("Checked all upper-bound constructions for orders 6–60.")


if __name__ == "__main__":
    census()
    constructions()
