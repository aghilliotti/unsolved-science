"""Exact formulas and graph specifications in the certified large-order range."""
from argparse import ArgumentParser
from collections import Counter


def cutoff(gamma, excess):
    return 1000 * (4*gamma + 2*excess - 1)**4


def radicand(a, b):
    return a*a + a*b + b*b


def eventual_minimum(order, gamma, excess):
    """A radical expression and the multigraph condition for all ties."""
    larger_edges = gamma + excess - 1
    degree, larger = divmod(order - gamma, gamma)
    smaller = gamma - larger
    cost = Counter()
    cost[radicand(2, 2)] += larger_edges
    if not larger:
        cost[radicand(degree, 1)] += gamma*degree - 2*larger_edges
        cost[radicand(degree, 2)] += 2*larger_edges
    else:
        higher_incidences = 2*larger_edges - smaller
        cost[radicand(degree, 1)] += smaller*(degree-1)
        cost[radicand(degree, 2)] += smaller
        cost[radicand(degree+1, 1)] += larger*(degree+1)-higher_incidences
        cost[radicand(degree+1, 2)] += higher_incidences
    return cost, f"{gamma} supports, {larger_edges} multigraph edges, " \
                 f"{smaller} degree-{degree} supports, {larger} degree-{degree+1} supports"


def eventual_maximum(order, gamma, excess):
    """A radical expression and the exact hub/arm arrangement."""
    hub_degree = order - gamma
    arms = gamma - 1
    selected_arms = min(excess + 1, arms)
    hub_edges = Counter({1: hub_degree, 2: 0})
    hub_edges[1] -= arms + (excess+1-selected_arms)
    hub_edges[2] += arms - selected_arms
    extras = Counter()
    if selected_arms:
        center = 2 + excess
        hub_edges[center] += 1
        extras[radicand(center,1)] += 1
    else:
        center = 1 + excess
        hub_edges[center] += 1
    selected_endpoints = max(selected_arms - 1, 0)
    ordinary_endpoints = excess - selected_endpoints
    hub_edges[3] += selected_endpoints
    hub_edges[2] += ordinary_endpoints
    extras[radicand(3,1)] += selected_endpoints
    extras[radicand(2,1)] += arms - selected_arms
    extras[radicand(center,3)] += selected_endpoints
    extras[radicand(center,2)] += ordinary_endpoints
    assert sum(hub_edges.values()) == hub_degree
    for neighbor_degree, count in hub_edges.items():
        extras[radicand(hub_degree, neighbor_degree)] += count
    return extras, f"hub degree {hub_degree}, {arms} two-edge arms, " \
                   f"{selected_arms} arms touched by the {excess}-edge star"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("gamma", type=int)
    parser.add_argument("excess", type=int, choices=(1, 2))
    args = parser.parse_args()
    if args.gamma < 1 or args.n < cutoff(args.gamma,args.excess):
        parser.error("Use the exact finite-order grammar below the proved cutoff.")
    for name, fn in (("Minimum", eventual_minimum), ("Maximum", eventual_maximum)):
        value, description = fn(args.n,args.gamma,args.excess)
        formula = " + ".join(f"{c}sqrt({r})" for r,c in sorted(value.items()) if c)
        print(name, formula)
        print(description)


if __name__ == "__main__":
    main()
