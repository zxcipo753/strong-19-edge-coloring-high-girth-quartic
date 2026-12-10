#!/usr/bin/env python3
"""Exact arithmetic and finite certificates for the strong edge-coloring paper."""

import itertools
import json
import os
from collections import Counter, deque
from decimal import Decimal
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def branch(p):
    return Fraction(2, 3) * (3 * p ** 2 - 2 * p ** 3)


def fraction_text(p):
    # Decimal(int) is exact even when the numerator exceeds 4300 decimal digits.
    return "{}/{}".format(Decimal(p.numerator), Decimal(p.denominator))


def theorem_parameters():
    phases = [Fraction(2, 3)]
    for _ in range(8):
        phases.append(branch(phases[-1]))
    p8 = phases[8]
    p9_bound = 2 * p8 ** 2
    check(0 < branch(p8) < p9_bound, "upper bound for the ninth iterate")
    check(Fraction("3.51018e-17") < p8 < Fraction("3.51019e-17"), "eighth iterate")
    # Four outward-rounded two-step calculations can also be checked by hand.
    upper = [phases[0], Fraction(3271609, 10**7), Fraction(4977892, 10**8),
             Fraction(4576868, 10**11), Fraction(3510242, 10**23)]
    for left, right in zip(upper, upper[1:]):
        check(branch(branch(left)) <= right < left, "two-step rational majorant")

    regimes = [
        ("single_haxell", 20, 20, 1, 9, 380, 903, 903, "4.5e-12"),
        ("single_local_lemma", 20, 50, 1, 9, 2450, 2223, 2450, "1.4e-4"),
        ("shared_haxell", 19, 44, 1, 9, 1892, 1959, 1959, "1.23e-5"),
        ("shared_local_lemma", 19, 125, 3, 10, 5250, 6121, 6121, "6.6e-40"),
    ]
    rows = {}
    for name, colors, s, extra, h, block_girth, lift, girth, cutoff in regimes:
        largest = s + extra
        threshold = s * ((s - 1 + extra - 1) // extra)
        check(threshold == block_girth, "block partition threshold")
        for residue in range(s):
            check(residue <= (threshold // s) * extra, "block capacity")
        if colors == 20:
            cross_degree = (4 - 2) + 4 * 2
            block_pairs = 8 * largest + 6
            for b in range(s, largest + 1):
                cyclic_pairs = sum(4 - min(i, 2) - min(b - 1 - i, 2) for i in range(b))
                check(cyclic_pairs == 6, "cyclic conflicts across both ends")
        else:
            cross_degree = 24 - 2
            block_pairs = 20 * largest + 6
            for b in range(s, largest + 1):
                internal = [min(i, 2) + min(b - 1 - i, 2) for i in range(b)]
                check(sum(24 - x for x in internal) == 20 * b + 6, "shared block sum")
        if name.endswith("haxell"):
            check(s == 2 * cross_degree, "transversal hypothesis")
            cut = {"cross_block_max_degree_bound": cross_degree}
        else:
            pairs = 414 if colors == 20 else 2566
            check(block_pairs == pairs and 3 * 2 * pairs <= s ** 2, "cut local lemma")
            cut = {"incident_pairs_bound": pairs, "overlap_including_self": 2 * pairs,
                   "three_times_overlap": 6 * pairs, "block_minimum_squared": s ** 2}
        length = 2 * (largest - 1)
        blue = 2 * (length + 1)
        quotient_girth = 2 * h + 5
        check(lift == (quotient_girth - 1) * (length + 1) + 1, "cycle lift")
        check(max(block_girth, lift) == girth, "physical girth")
        ball = 1 + blue * sum((blue - 1) ** i for i in range(h))
        overlap = 9 * length * ball ** 2
        ph = p8 if h == 9 else p9_bound
        hand_bound = upper[-1] if h == 9 else 2 * upper[-1] ** 2
        product = 3 * comb(4, 3) * ph ** 3 * overlap
        check(0 < product <= 12 * hand_bound ** 3 * overlap < Fraction(cutoff) < 1,
              "branching local lemma")
        if name == "shared_haxell":
            check(Fraction("1.22e-5") < product, "shared-cut approximation")
        rows[name] = {"colors": colors, "block_sizes": list(range(s, largest + 1)),
                      "cut": cut, "block_threshold": threshold, "max_segment_edges": length,
                      "height": h, "blue_degree_bound": blue, "blue_ball_bound": ball,
                      "overlap_including_self": overlap, "required_quotient_girth": quotient_girth,
                      "lift_threshold": lift, "physical_girth": girth,
                      "strict_upper_bound_on_three_p_times_overlap": cutoff}
    return {"p0_through_p8": [fraction_text(p) for p in phases],
            "p9_upper_bound": "2*p8^2", "regimes": rows}


def neighbors(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        check(0 <= u < v < n and v not in adj[u], "simple ordered edge")
        adj[u].add(v)
        adj[v].add(u)
    return adj


def levi_edges():
    points = [v for v in itertools.product(range(3), repeat=3)
              if next((a for a in v if a), 0) == 1]
    check(len(points) == 13, "projective points")
    return [(i, j + 13) for i, p in enumerate(points) for j, line in enumerate(points)
            if sum(a * b for a, b in zip(p, line)) % 3 == 0]


def conflicts(edges, adj):
    graph = [set() for _ in edges]
    for i, j in itertools.combinations(range(len(edges)), 2):
        a, b = edges[i]
        c, d = edges[j]
        if {c, d} & ({a, b} | adj[a] | adj[b]):
            graph[i].add(j)
            graph[j].add(i)
    return graph


def graph_girth(adj):
    shortest = None
    for root in range(len(adj)):
        distance, parent = {root: 0}, {root: None}
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for w in sorted(adj[v]):
                if w not in distance:
                    distance[w], parent[w] = distance[v] + 1, v
                    queue.append(w)
                elif parent[v] != w and parent[w] != v:
                    bound = distance[v] + distance[w] + 1
                    shortest = bound if shortest is None else min(shortest, bound)
    return shortest


def factor_pair(n, edges):
    """Orient closed trails, then alternate in the out-copy/in-copy graph."""
    incident = [set() for _ in range(n)]
    for i, (v, w) in enumerate(edges):
        incident[v].add(i)
        incident[w].add(i)
    check(all(len(s) == 4 for s in incident), "factor split requires quartic input")
    copies = [[] for _ in range(2 * n)]
    for start in range(n):
        while incident[start]:
            v = start
            while True:
                i = min(incident[v])
                a, b = edges[i]
                w = a + b - v
                incident[v].remove(i)
                incident[w].remove(i)
                copies[v].append((w + n, i))
                copies[w + n].append((v, i))
                v = w
                if v == start:
                    break
    check(all(len(s) == 2 for s in copies), "two incoming and two outgoing incidences")
    factors = [set(), set()]
    used = set()
    for start in range(2 * n):
        v, parity = start, 0
        while True:
            available = [(w, i) for w, i in copies[v] if i not in used]
            if not available:
                break
            w, i = min(available)
            factors[parity].add(i)
            used.add(i)
            parity = 1 - parity
            v = w
        check(v == start and parity == 0, "even bipartite circuit")
    check(factors[0].isdisjoint(factors[1]) and len(used) == len(edges), "edge partition")
    for part in factors:
        degree = Counter(v for i in part for v in edges[i])
        check(all(degree[v] == 2 for v in range(n)), "spanning two-factor")
    return factors


def induced_edge_count(graph, vertices):
    vertices = set(vertices)
    return sum(len(graph[v] & vertices) for v in vertices) // 2


def one_shot(graph, root):
    """Inclusion-exclusion for repeated surviving colors at a fixed edge."""
    def visit(candidates, size, union):
        contribution = (Fraction((-1) ** size, 20 ** (size - 1)) *
                        Fraction(19, 20) ** len(union)) if size >= 2 else Fraction(0)
        for j, v in enumerate(candidates):
            rest = [w for w in candidates[j + 1:] if w not in graph[v]]
            contribution += visit(rest, size + 1, union | graph[v])
        return contribution
    return visit(sorted(graph[root]), 0, set())


def tree_control():
    # Four levels on both sides include the full conflict neighborhoods of
    # the 24 neighbors of the root edge, which is all inclusion-exclusion reads.
    edges = [(0, 1)]
    frontier = [0, 1]
    n = 2
    for _ in range(4):
        children = []
        for parent in frontier:
            for child in range(n, n + 3):
                edges.append((parent, child))
                children.append(child)
            n += 3
        frontier = children
    graph = conflicts(edges, neighbors(n, edges))
    check(len(graph[0]) == 24 and all(len(graph[v]) == 24 for v in graph[0]),
          "edge-rooted tree depth")
    check(induced_edge_count(graph, graph[0]) == 87, "tree neighborhood count")
    return one_shot(graph, 0)


def finite_controls():
    blowup = sorted({tuple(sorted((2*i+a, 2*((i+1) % 5)+b)))
                     for i in range(5) for a in range(2) for b in range(2)})
    adj = neighbors(10, blowup)
    conflict = conflicts(blowup, adj)
    blow_factors = factor_pair(10, blowup)
    check(len(blowup) == 20 and all(len(s) == 19 for s in conflict), "complete conflict graph")
    check(graph_girth(adj) == 4, "girth of the five-cycle blow-up")
    check(all(len(f) == 10 and induced_edge_count(conflict, f) == 45 for f in blow_factors),
          "two ten-cliques")
    edges = levi_edges()
    adj = neighbors(26, edges)
    check(len(edges) == 52 and graph_girth(adj) == 6, "Levi graph size and girth")
    graph = conflicts(edges, adj)
    check(all(len(s) == 24 and induced_edge_count(graph, s) == 114 for s in graph),
          "Levi conflict neighborhoods")
    split = factor_pair(26, edges)
    factor_degrees = [max(len(graph[v] & f) for v in f) for f in split]
    check(factor_degrees == [12, 12], "Levi factor conflict degrees")
    # Each of these bipartite factors breaks into two perfect matchings.
    edge_colors = {}
    for j, f in enumerate(split):
        at = [[] for _ in adj]
        for i in sorted(f):
            for v in edges[i]:
                at[v].append(i)
        for i in sorted(f):
            if i in edge_colors:
                continue
            v, start = edges[i][0], edges[i][0]
            label = 0
            while True:
                edge_colors[i] = 2*j + label
                v = sum(edges[i]) - v
                i = next(k for k in at[v] if k != i)
                label = 1 - label
                if v == start:
                    break
            check(label == 0, "even factor cycle")
    edge_colors[0] = 4
    missing = []
    for v in range(26):
        used = {edge_colors[i] for i, e in enumerate(edges) if v in e}
        check(len(used) == 4, "proper five-edge-coloring")
        missing.append((set(range(5)) - used).pop())
    equal = sum(missing[v] == missing[w] for v, w in edges)
    twice = sum(2 * induced_edge_count(graph, [i for i in edge_colors if edge_colors[i] == c])
                for c in range(5))
    mean = Fraction(twice, 52)
    check(mean == 4 + Fraction(equal, 26) == 6 - Fraction(6, 26), "five-matching identity")
    saving = Fraction(comb(24, 2) - (15 + 18 + 54), 20) * Fraction(19, 20) ** 24
    exact = one_shot(graph, 0)
    tree_exact = tree_control()
    check(0 < tree_exact < 1 < exact <= saving < 3 < 5, "one-shot bounds")
    return edges, graph, {"blowup": {"vertices": 10, "girth": 4, "edges": 20,
                                     "conflict_edges": 190,
                                     "factor_edge_indices": [sorted(f) for f in blow_factors]},
                          "levi": {"vertices": 26, "edges": 52, "girth": 6,
                                   "edges_in_each_conflict_neighborhood": 114,
                                   "factor_edge_indices": [sorted(f) for f in split],
                                   "factor_max_conflict_degrees": factor_degrees,
                                   "five_matching_mean_example": str(mean),
                                   "one_shot_expectation_at_edge_zero": str(exact)},
                          "quartic_tree_one_shot_expectation": str(tree_exact),
                          "universal_quartic_girth_six_one_shot_upper": str(saving)}


def surplus_bounds():
    discard = Fraction(7, 323)
    check(7 * comb(6, 4) == 105 and Fraction(105, comb(20, 4)) == discard, "discard")
    pair = Fraction(comb(4, 2), comb(20, 2))
    check(pair == Fraction(3, 95), "active pair")
    results = {}
    for girth, allowance, target in [(6, Fraction(5, 2), Fraction(687, 16150)),
                                     (7, Fraction(1), Fraction(27, 323))]:
        values = []
        for u in range(16, 21):
            t = Fraction(11 * u - 27, 2) if girth == 6 else Fraction(4 * u - 9)
            for c in range(7):
                check(comb(c, 2) + (min(3, c) + allowance) * (u - c) <= t,
                      "geometry for central sites")
            values.append(Fraction(u, 10) - 1 - pair * (Fraction(comb(u, 2), 10) + t / 15))
        check(min(values) == values[0] and min(values) - discard == target, "surplus minimum")
        if girth == 6:
            check((values[0], values[-1]) == (Fraction(61, 950), Fraction(187, 950)),
                  "girth-six endpoints")
        else:
            check((values[0], values[-1]) == (Fraction(2, 19), Fraction(119, 475)),
                  "girth-seven endpoints")
        results[str(girth)] = {"before_discard_by_singletons_16_to_20": list(map(str, values)),
                               "discard_upper": str(discard), "net_lower_bound": str(target)}
    return results


def local_masks(graph, indices):
    return tuple(sum(1 << i for i, w in enumerate(indices) if w in graph[v]) for v in indices)


def coloring_counter(masks):
    """Count labeled proper colorings by the complete color class of the least vertex."""
    @lru_cache(None)
    def count(vertices, k):
        if not vertices:
            return 1
        if not k:
            return 0
        anchor = vertices & -vertices
        candidates = vertices & ~anchor & ~masks[anchor.bit_length() - 1]

        def classes(chosen, rest):
            total = count(vertices ^ chosen, k - 1)
            while rest:
                bit = rest & -rest
                rest ^= bit
                total += classes(chosen | bit, rest & ~masks[bit.bit_length() - 1])
            return total
        return k * classes(anchor, candidates)
    return count


def without_conflict(masks, i, j):
    cleared = list(masks)
    cleared[i] &= ~(1 << j)
    cleared[j] &= ~(1 << i)
    return tuple(cleared)


def witness(edges, graph, indices, expected_clique):
    masks = local_masks(graph, indices)
    n = len(indices)
    full = (1 << n) - 1
    count = coloring_counter(masks)
    n5 = count(full, 5)
    deletions = [count(full ^ (1 << i), 4) for i in range(n)]
    check(count(full, 4) == 0 < n5 and min(deletions) > 0, "five-vertex-criticality")
    clique = max(len(s) for k in range(1, n + 1) for s in itertools.combinations(indices, k)
                 if all(w in graph[v] for v, w in itertools.combinations(s, 2)))
    load = Counter(v for i in indices for v in edges[i])
    max_load = max(load[v] + load[w] - (i in indices) for i, (v, w) in enumerate(edges))
    check(max_load == expected_clique == clique and max_load <= 4, "double-star load and clique number")
    pairs = [(i, j) for i, j in itertools.combinations(range(n), 2) if masks[i] & (1 << j)]
    # Also give an edge-minimal five-chromatic spanning subgraph.
    sparse, removed = masks, []
    for i, j in pairs:
        trial = without_conflict(sparse, i, j)
        if coloring_counter(trial)(full, 4) == 0:
            sparse = trial
            removed.append((indices[i], indices[j]))
    check(coloring_counter(sparse)(full, 5) > 0 and coloring_counter(sparse)(full, 4) == 0,
          "chromatic number of spanning subgraph")
    for i, j in pairs:
        if sparse[i] & (1 << j):
            check(coloring_counter(without_conflict(sparse, i, j))(full, 4) > 0,
                  "edge-critical spanning subgraph")
    return {"edge_indices": indices, "physical_edges": [edges[i] for i in indices],
            "maximum_double_star_load": max_load, "clique_number": clique,
            "labeled_four_colorings": 0, "labeled_five_colorings": n5,
            "four_colorings_after_each_vertex_deletion": deletions,
            "removed_conflicts_for_edge_critical_spanning_subgraph": removed}


def slide_component(masks, start):
    n = len(masks)
    check(start.count(-1) == 1 and all(c in range(-1, 4) for c in start), "initial hole")
    check(all(start[i] != start[j] for i, j in itertools.combinations(range(n), 2)
              if masks[i] & (1 << j)), "proper starting state")
    states = {start: 0}
    queue = deque([start])
    transitions = []
    while queue:
        state = queue.popleft()
        hole = state.index(-1)
        where = [[] for _ in range(4)]
        for i, color in enumerate(state):
            if masks[hole] & (1 << i):
                where[color].append(i)
        for c, sites in enumerate(where):
            if len(sites) != 1:
                continue
            v = sites[0]
            new = list(state)
            new[hole], new[v] = c, -1
            dest = tuple(new)
            if dest not in states:
                states[dest] = len(states)
                queue.append(dest)
            if states[state] < states[dest]:
                transitions.append((states[state], states[dest], c))
    cycles = Counter()
    for c, d in itertools.combinations(range(4), 2):
        adj = [set() for _ in states]
        for i, j, label in transitions:
            if label in (c, d):
                adj[i].add(j)
                adj[j].add(i)
        check(max(map(len, adj)) <= 2, "two-label degree")
        seen = set()
        for root in range(len(adj)):
            if root in seen:
                continue
            component = {root}
            todo = [root]
            while todo:
                add = adj[todo.pop()] - component
                component.update(add)
                todo.extend(add)
            seen.update(component)
            if all(len(adj[v]) == 2 for v in component):
                cycles[len(component)] += 1
    v, e, f2 = len(states), len(transitions), sum(cycles.values())
    check((v, e, f2) == (648, 912, 72) and cycles == {10: 72}, "one-hole component")
    check(e-v-f2 == 192 and Fraction(e-v-f2, v) == Fraction(8, 27) > Fraction(687, 16150),
          "Levi surplus")
    return {"initial_state": start, "V": v, "E": e, "F2": f2,
            "two_color_cycles_by_length": dict(sorted(cycles.items())),
            "surplus": e-v-f2, "surplus_per_state": str(Fraction(e-v-f2, v))}


def main():
    os.environ["OMP_NUM_THREADS"] = "1"
    regimes = theorem_parameters()
    residual = surplus_bounds()
    edges, graph, controls = finite_controls()
    nine = [18, 27, 28, 31, 36, 37, 39, 47, 49]
    thirteen = [17, 23, 25, 27, 28, 35, 38, 42, 43, 45, 47, 48, 50]
    w9 = witness(edges, graph, nine, 4)
    w13 = witness(edges, graph, thirteen, 3)
    check(w9["labeled_five_colorings"] == 3240 and w13["labeled_five_colorings"] == 54360,
          "labeled five-coloring certificates")
    counts9 = w9["four_colorings_after_each_vertex_deletion"]
    counts13 = w13["four_colorings_after_each_vertex_deletion"]
    check(w9["physical_edges"] == [(4, 15), (6, 24), (7, 13), (7, 25), (9, 15),
                                   (9, 18), (9, 23), (11, 24), (12, 18)], "nine physical edges")
    check(w13["physical_edges"] == [(4, 14), (5, 25), (6, 18), (6, 24), (7, 13),
                                    (8, 23), (9, 22), (10, 21), (10, 22), (11, 19),
                                    (11, 24), (12, 16), (12, 20)], "thirteen physical edges")
    check(counts9 == [96, 48, 48, 48, 72, 72, 120, 48, 96] and sum(counts9) == 648,
          "nine vertex-deletion certificates")
    check((min(counts13), max(counts13)) == (24, 408), "thirteen vertex-deletion certificates")
    check(w9["removed_conflicts_for_edge_critical_spanning_subgraph"] ==
          [(27, 37), (28, 39), (31, 39), (36, 47)], "first spanning certificate")
    check(w13["removed_conflicts_for_edge_critical_spanning_subgraph"] ==
          [(23, 38), (23, 45), (28, 35), (28, 47)], "second spanning certificate")
    start = (-1, 0, 2, 1, 1, 3, 0, 3, 2)
    w9["slide_component"] = slide_component(local_masks(graph, nine), start)
    result = {"high_girth": regimes, "finite_controls": controls, "four_color_slice": residual,
              "levi_witnesses": {"nine_edges": w9, "thirteen_edges": w13}}
    path = Path(__file__).resolve().with_name("verification_summary.json")
    path.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print("PASS")


if __name__ == "__main__":
    main()
