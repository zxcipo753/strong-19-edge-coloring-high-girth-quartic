#!/usr/bin/env python3
"""Verify the high-girth coloring certificates, neighborhood census, and odd-cycle residuals.

Standard library only. All probabilities used for certification are exact rational
upper bounds. Finite coloring controls are separate from the existence proof.
"""

import json
from concurrent.futures import ProcessPoolExecutor
from math import gcd
import random
from collections import defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

# Point masses are upper bounds in units of 2^-256.
Q = 1 << 256


def require(cond, msg=""):
    if not cond:
        raise RuntimeError(msg)


def factor_patterns(o, p):
    dirs = (1, 0, 0) if o else (1, 1, 0)
    for bits in product(range(2), repeat=3):
        if any(h and not d for h, d in zip(bits, dirs)):
            continue
        t = sum(bits)
        yield dirs, bits, p**t * (1 - p) ** (sum(dirs) - t)


def ceil_div(a, b):
    return (a + b - 1) // b


def law(p):
    return (max(1 - 2 * p, 0), min(p, 1 - p), max(2 * p - 1, 0))


def patterns(o, h, p, q2=None):
    if q2 is None:
        q2 = max(2 * p - 1, 0)
    pp = (1 - 2 * p + q2, p - q2, q2)
    if o == 1:  # parent edge points up, outgoing at this vertex
        directions = (0, 1, 1)
    else:
        directions = (0, 0, 1)
    for bits in product(range(2), repeat=3):
        a, b, c = bits
        weight = (
            pp[h + a] / (p if h else 1 - p) * (p if b else 1 - p) if o else pp[a + b]
        ) * (p if c else 1 - p)
        if weight:
            yield directions, bits, weight


def merge(row, selected):
    out = defaultdict(int)
    for (a, b, g), w in row.items():
        out[a, b, g if selected else -1] += w
    return out


def summaries(rows):
    # Sum child bounds, retaining only the selected grandchildren bounds.
    # Combine the first two children before introducing the third. All entries
    # are nonnegative integers, with no rounding at this stage.
    pairs = defaultdict(int)
    for (lo0, hi0, b0), w0 in rows[0].items():
        for (lo1, hi1, b1), w1 in rows[1].items():
            pair = tuple(sorted(b for b in (b0, b1) if b >= 0))
            pairs[lo0 + lo1, hi0 + hi1, pair] += w0 * w1
    out = defaultdict(int)
    for (lo, hi, pair), weight in pairs.items():
        for (lo2, hi2, b2), w2 in rows[2].items():
            values = tuple(sorted(pair + (b2,))) if b2 >= 0 else pair
            out[lo + lo2, hi + hi2, values] += weight * w2
    return out


@lru_cache(maxsize=95000)
def responses(k, m, h, lo, hi, gs):
    """Compute the three message bounds at each admissible parent load."""
    d = len(gs)
    cap = min(m, h + d)
    answers = []
    for s in range(m + 1):
        a = d
        while a:
            B = lo if h + a < cap else hi
            if s + a + B - 1 + gs[d - a] >= k:
                break
            a -= 1
        answers.append((a, lo if h + a < cap else hi))
    return tuple(
        (answers[max(0, s - 1)][0], answers[s][0], answers[s][1]) for s in range(m + 1)
    )


def step(x, p, k, m, kind="oriented", q2=None):
    """Propagate conditional upper masses one physical generation toward the root."""
    nxt = {}
    mrg = {}
    for s in range(m + 1):
        for o in (0, 1):
            for h in (0, 1):
                mrg[s, o, h] = merge(x[s, o, h], h)
    for o in (0, 1):
        for h in (0, 1):
            cases = defaultdict(Fraction)
            for dirs, bits, q in (
                patterns(o, h, p, q2) if kind == "oriented" else factor_patterns(o, p)
            ):
                tag = tuple(sorted(zip(dirs, bits)))
                cases[tag] += q
            totals = [defaultdict(int) for _ in range(m + 1)]
            for tag, alpha in cases.items():
                cap = min(m, h + sum(b for _, b in tag))
                rows = [mrg[cap, t, b] for t, b in tag]
                accum = [defaultdict(int) for _ in range(m + 1)]
                for (lo, hi, gs), weight in summaries(rows).items():
                    keys = responses(k, m, h, lo, hi, gs)
                    for dct, key in zip(accum, keys):
                        dct[key] += weight
                denom = Q * Q * alpha.denominator
                for dst, src in zip(totals, accum):
                    for key, w in src.items():
                        dst[key] += ceil_div(alpha.numerator * w, denom)
            for s, row in enumerate(totals):
                nxt[s, o, h] = row
    return nxt


def start(p, m):
    x = {}
    for s in range(m + 1):
        for o in (0, 1):
            for h in (0, 1):
                a = (3 - h if o else 2) if p <= Fraction(1, 2) else 3
                b = (8 if o else 7) if p <= Fraction(1, 2) else 9
                x[s, o, h] = {(a, a, b): Q}
    return x


def star_probability(x, p, k, m, kind="oriented"):
    # A root with exactly m core incidences. Condition on its four raw bits.
    ans = Fraction()
    for out_count, in_count in product(range(3), repeat=2):
        if out_count + in_count < m:
            continue
        q = law(p)[out_count] * (2 if out_count == 1 else 1)
        q *= p**in_count * (1 - p) ** (2 - in_count) * (2 if in_count == 1 else 1)
        if kind == "factor":
            if out_count:
                continue
            q = p**in_count * (1 - p) ** (2 - in_count) * (2 if in_count == 1 else 1)
        if not q:
            continue
        bits = (
            int(out_count >= 1),
            int(out_count == 2),
            int(in_count >= 1),
            int(in_count == 2),
        )
        # For fixed total A, count at least m inequalities b_i >= k+1-m-A.
        rows = []
        for i, h in enumerate(bits):
            row = defaultdict(int)
            for (_, a, b), w in x[m, int(i >= 2), h].items():
                row[a, b if h else -1] += w
            rows.append(row)
        # Polynomial product in two small variables, one for A, one for the hit count.
        good = 0
        for A in range(13):
            cutoff = k + 1 - m - A
            layer = {(0, 0): 1}
            for h, row in zip(bits, rows):
                joined = defaultdict(int)
                for (a, b), w in row.items():
                    joined[a, int(h and b >= cutoff)] += w
                following = defaultdict(int)
                for (n, j), wt in layer.items():
                    for (a, inc), w in joined.items():
                        if n + a <= A:
                            following[n + a, j + inc] += wt * w
                layer = following
            good += sum(layer.get((A, j), 0) for j in range(m, 5))
        ans += q * Fraction(good, Q**4)
    return ans


def root_probabilities(k, p, m, heights, kind):
    """Return outward upper bounds at the specified physical branch heights."""
    x = start(p, m)
    if kind == "factor":
        x = {(s, o, h): {(2 - o, 2 - o, 6): Q} for s, o, h in x}
    result = {}
    for height in range(1, max(heights) + 1):
        x = step(x, p, k, m, kind)
        if height in heights:
            result[height] = star_probability(x, p, k, m, kind)
    return result


def edge(x, y):
    return (x, y) if x < y else (y, x)


def adjacency(n, edges):
    out = [set() for _ in range(n)]
    for a, b in edges:
        require(0 <= a < b < n and b not in out[a], "invalid or repeated physical edge")
        out[a].add(b)
        out[b].add(a)
    return out


def girth(adj):
    best = len(adj) + 1
    for u in range(len(adj)):
        level = {u: 0}
        parent = {u: -1}
        queue = deque([u])
        while queue:
            x = queue.popleft()
            for y in adj[x]:
                if y not in level:
                    level[y] = level[x] + 1
                    parent[y] = x
                    queue.append(y)
                elif y != parent[x] and x != parent[y]:
                    best = min(best, 1 + level[x] + level[y])
    return best if best <= len(adj) else None


def conflicts(adj, edges):
    stars = [set() for _ in adj]
    for i, (x, y) in enumerate(edges):
        stars[x].add(i)
        stars[y].add(i)
    out = []
    for i, (x, y) in enumerate(edges):
        around = {x, y} | adj[x] | adj[y]
        out.append(set().union(*(stars[v] for v in around)) - {i})
    return out


def factors_and_tails(n, edges):
    rem = [set() for _ in range(n)]
    for i, (x, y) in enumerate(edges):
        rem[x].add(i)
        rem[y].add(i)
    split = [[] for _ in range(2 * n)]
    tails = [[] for _ in range(n)]
    for u in range(n):
        v = u
        while rem[v]:
            i = min(rem[v])
            a, b = edges[i]
            w = a + b - v
            rem[v].remove(i)
            rem[w].remove(i)
            split[v].append((w + n, i))
            split[w + n].append((v, i))
            tails[v].append(i)
            v = w
        require(v == u, "quartic factorization invariant")
    require(all(len(s) == 2 for s in split), "quartic factorization invariant")
    used = set()
    f = [set(), set()]
    for u in range(2 * n):
        v = u
        parity = 0
        while True:
            choices = [(w, i) for w, i in split[v] if i not in used]
            if not choices:
                break
            w, i = min(choices)
            used.add(i)
            f[parity].add(i)
            parity ^= 1
            v = w
        require(v == u and not parity, "quartic factorization invariant")
    require(
        (
            all(
                sum(i in row for i in range(len(edges)) if v in edges[i]) == 2
                for row in f
                for v in range(n)
            )
        ),
        "quartic factorization invariant",
    )
    return f, tails


def projective_points(dim):
    return [
        v for v in product(range(3), repeat=dim) if next((a for a in v if a), 0) == 1
    ]


def cages():
    pts = projective_points(3)
    pg = [
        (i, 13 + j)
        for i, p in enumerate(pts)
        for j, q in enumerate(pts)
        if sum(x * y for x, y in zip(p, q)) % 3 == 0
    ]
    pts = projective_points(4)
    index = {p: i for i, p in enumerate(pts)}
    lines = set()
    for p, q in combinations(pts, 2):
        if (p[0] * q[1] - p[1] * q[0] + p[2] * q[3] - p[3] * q[2]) % 3:
            continue
        row = set()
        for a, b in product(range(3), repeat=2):
            if not (a or b):
                continue
            z = [(a * x + b * y) % 3 for x, y in zip(p, q)]
            scale = next(y for y in z if y)
            row.add(index[tuple(t * scale % 3 for t in z)])
        lines.add(tuple(sorted(row)))
    require(len(lines) == 40, "finite incidence graph or cage data")
    w3 = [(v, 40 + j) for j, line in enumerate(sorted(lines)) for v in line]
    robertson = [edge(i, (i + 1) % 12) for i in range(12)]
    robertson += (
        [(i, 12 + i % 4) for i in range(12)]
        + [(i, 16 + i % 3) for i in range(12)]
        + [(12, 14), (13, 15)]
    )
    # A. E. Brouwer's cage catalogue, https://aeb.win.tue.nl/drg/graphs/cages/cages.html
    codes = (
        "1,2,3,4 5,6,7 8,9,10 11,12,13 14,15,16 17,18,19 20,21,22 23,24,25 "
        "26,27,28 29,30,31 32,33,34 35,36,37 38,39,40 41,42,43 44,45,46 "
        "47,48,49 50,51,52 33,37,57 28,41,60 30,38,48 31,35,66 32,42,52 "
        "27,39,54 29,43,61 26,36,46 34,40,63 47,53 43,45 52,56 49,59 51,62 "
        "46,57 44,65 50,55 48,64 48,56 51,65 45,59 44,53 49,55 52,57 46,64 "
        "47,62 50 61 63 - 58 - 65 66 54 - 59,66 58,64 56,62 61 58 61 64 "
        "63,65,66 - 63 - - - -"
    ).split()
    require(len(codes) == 67, "finite incidence graph or cage data")
    cage7 = [(i, int(j)) for i, s in enumerate(codes) if s != "-" for j in s.split(",")]
    return [
        ("Robertson", 19, robertson, 5),
        ("PG(2,3)", 26, pg, 6),
        ("(4,7)-cage", 67, cage7, 7),
        ("W(3)", 80, w3, 8),
    ]


def quartic_block_graph(multiple):
    bits = "".join(format(ord(a) - 63, "06b") for a in "K?B@vBaN?yZ?"[1:])
    piece = [
        (i, j)
        for bit, (i, j) in zip(bits, ((i, j) for j in range(12) for i in range(j)))
        if bit == "1"
    ]
    out = []
    off = 2
    for b in range(4):
        last = 0
        for cut in [(6, 8), (2, 6)] if multiple or b == 0 else [(6, 8)]:
            out.extend((off + i, off + j) for i, j in piece if (i, j) != cut)
            out.append(edge(last, off + cut[0]))
            last = off + cut[1]
            off += 12
        out.append(edge(last, 1))
    return off, sorted(out)


def greedy_coloring(graph, sites):
    remaining = set(sites)
    cols = {}
    used = {v: set() for v in remaining}
    while remaining:
        v = max(remaining, key=lambda z: (len(used[z]), len(graph[z] & remaining), -z))
        c = 0
        while c in used[v]:
            c += 1
        cols[v] = c
        remaining.remove(v)
        for w in graph[v] & remaining:
            used[w].add(c)
    require(
        all(cols[v] != cols[w] for v in cols for w in graph[v] if w in cols),
        "greedy_coloring: all(cols[v] != cols[w] for v in cols for w in graph[v] if w in cols)",
    )
    return len(set(cols.values()))


def count_colorable(graph, sites, k):
    # Count by canonical first occurrences; restore multiplicities of named colors.
    sites = set(sites)
    cols = {}

    def count(r, used):
        if not r:
            return 1
        x = max(
            r,
            key=lambda v: (
                len({cols[y] for y in graph[v] if y in cols}),
                len(graph[v] & r),
                -v,
            ),
        )
        blocked = {cols[y] for y in graph[x] if y in cols}
        total = 0
        for c in range(min(k, used + 1)):
            if c in blocked:
                continue
            cols[x] = c
            total += (k - used if c == used else 1) * count(r - {x}, max(used, c + 1))
            del cols[x]
        return total

    return count(sites, 0)


def core(graph, sites, k):
    left = set(sites)
    while left:
        doomed = {v for v in left if len(graph[v] & left) < k}
        if not doomed:
            break
        left -= doomed
    return left


def switched_cage(n, edges, seed):
    """Cross two copies at randomly chosen edges, preserving the girth lower bound."""
    rng = random.Random(seed)
    left, right = rng.choices(sorted(edges), k=2)
    surviving = set(edges) - {left}
    surviving.update((a + n, b + n) for a, b in edges if (a, b) != right)
    a, b = left
    c, d = right
    surviving.update((edge(a, n + c), edge(b, n + d)))
    return sorted(surviving)


def test_controls():
    projective_plane = {}
    graphs = cages()
    for name, n, es, g in list(graphs[:3]):
        graphs.append(("switched g" + str(g), 2 * n, switched_cage(n, es, 9157 + n), g))
    blow = sorted(
        {
            edge(2 * i + s, 2 * ((i + 1) % 5) + t)
            for i, s, t in product(range(5), range(2), range(2))
        }
    )
    graphs.insert(0, ("C5 blow-up", 10, blow, 4))
    for b in (False, True):
        n, es = quartic_block_graph(b)
        graphs.append(("G" + str(n), n, es, 4))
    circ = sorted({edge(i, (i + d) % 11) for i in range(11) for d in (1, 3)})
    graphs.append(("C11(1,3)", 11, circ, 4))
    for n in (28, 60, 100):
        rng = random.Random(1705 + n)
        base = {edge(i, (i + 1) % n) for i in range(n)}
        while True:
            c = rng.sample(range(n), n)
            other = {edge(c[i - 1], c[i]) for i in range(n)}
            if base.isdisjoint(other):
                break
        graphs.append(("random " + str(n), n, sorted(base | other), None))
    rng = random.Random(31409)
    for name, n, es, expected_g in graphs:
        edges = sorted(es)
        adj = adjacency(n, edges)
        g = girth(adj)
        J = conflicts(adj, edges)
        require(
            all(len(row) == 4 for row in adj),
            "finite graph coloring or conflict bounds",
        )
        if expected_g:
            require(expected_g == g, (name, g))
        ff, tails = factors_and_tails(n, edges)
        local = []
        for part in ff:
            for e in part:
                N = J[e] & part
                z = sum(len(J[f] & N) for f in N) // 2
                local.append(z)
                if g >= 5:
                    require(
                        (
                            len(N) == 12
                            and 15 <= z <= (43 if g == 5 else 26 if g == 6 else 15)
                        ),
                        "finite graph coloring or conflict bounds",
                    )
        tested = greedy_coloring(J, range(len(J)))
        if name == "C5 blow-up":
            require(
                tested == 20 and all(len(x) == 19 for x in J),
                "finite graph coloring or conflict bounds",
            )
        if name == "C11(1,3)":
            witness = [
                (0, 8),
                (0, 10),
                (1, 4),
                (1, 9),
                (2, 3),
                (2, 5),
                (3, 4),
                (5, 8),
                (6, 7),
                (6, 9),
                (7, 10),
            ]
            part = {edges.index(e) for e in witness}
            require(
                all(sum(v in e for e in witness) == 2 for v in range(11)),
                "finite graph coloring or conflict bounds",
            )
            require(
                all(len(J[e] & part) == 10 for e in part),
                "finite graph coloring or conflict bounds",
            )
        if name == "PG(2,3)":
            for sub, expected_count, expected_load, expected_range in [
                ([18, 27, 28, 31, 36, 37, 39, 47, 49], 3240, 4, (48, 120)),
                (
                    [17, 23, 25, 27, 28, 35, 38, 42, 43, 45, 47, 48, 50],
                    54360,
                    3,
                    (24, 408),
                ),
            ]:
                sites = set(sub)
                loads = [sum(v in edges[i] for i in sites) for v in range(n)]
                load = max(
                    loads[a] + loads[b] - int(i in sites)
                    for i, (a, b) in enumerate(edges)
                )
                clique = max(
                    len(cl)
                    for r in range(1, len(sub) + 1)
                    for cl in combinations(sub, r)
                    if all(b in J[a] for a, b in combinations(cl, 2))
                )
                counts = [count_colorable(J, sub, k) for k in (4, 5)]
                deletions = [count_colorable(J, sites - {v}, 4) for v in sub]
                require(
                    counts == [0, expected_count],
                    "finite graph coloring or conflict bounds",
                )
                require(
                    (min(deletions), max(deletions)) == expected_range,
                    "finite graph coloring or conflict bounds",
                )
                require(
                    load == clique == expected_load,
                    "finite graph coloring or conflict bounds",
                )
                control = dict(
                    edge_indices=sub,
                    clique_number=clique,
                    max_load=load,
                    four_colorings=counts[0],
                    five_colorings=counts[1],
                    four_colorings_after_deletion=deletions,
                )
                if len(sub) == 9:
                    induced = [{j for j, v in enumerate(sub) if v in J[u]} for u in sub]
                    component = slide_census(induced, (-1, 0, 2, 1, 1, 3, 0, 3, 2))
                    require(
                        component == (648, 912, 72),
                        "finite graph coloring or conflict bounds",
                    )
                    control["slide_component_V_E_F2"] = component
                projective_plane["D" + str(len(sub))] = control
        for _ in range(12):
            A = set()
            for i, j in tails:
                r = rng.randrange(40)
                if r < 19:
                    A.add(i)
                elif r < 38:
                    A.add(j)
            for sites, k in ((A, 9), (set(range(len(edges))) - A, 10)):
                left = core(J, sites, k)
                if g >= 5:
                    d = [0] * n
                    for e in left:
                        for v in edges[e]:
                            d[v] += 1
                    for e in left:
                        u, v = edges[e]
                        require(
                            (
                                sum(d[w] for w in adj[u] - {v})
                                + sum(d[w] for w in adj[v] - {u})
                                == len(J[e] & left)
                            ),
                            "finite graph coloring or conflict bounds",
                        )
        print(
            "  %-14s n=%3d  girth=%d  factor-neighborhood=%d..%d  verified greedy colors=%d"
            % (name, n, g, min(local), max(local), tested)
        )
    return projective_plane


def templates():
    """Enumerate the colored overlaps of the six centers in a girth-five patch."""
    capacities = (1, 2, 2)

    def partial(rows):
        for r in product(range(4), repeat=3):  # 0 unused, 1 RR, 2 R-blue, 3 blue-R
            i = len(rows)
            if (
                sum(x in (1, 2) for x in r) > capacities[i]
                or r.count(3) > 3 - capacities[i]
            ):
                continue
            if i == 2 and rows[1] > r:
                continue
            mat = rows + (r,)
            cols = list(zip(*mat))
            if any(
                sum(x in (1, 3) for x in c) > cap or c.count(2) > 3 - cap
                for c, cap in zip(cols, capacities)
            ):
                continue
            if i < 2:
                yield from partial(mat)
            elif cols[1] <= cols[2]:
                yield mat

    yield from partial(())


def optimize(mat, best):
    """Search all positive-gain leaf joins that could improve the given bound."""
    # 0,1 are the endpoints, 2,3,4 and 5,6,7 are the six branch centers.
    fixed = [(0, 1, 1)] + [
        (u, 2 + 3 * u + i, int(i == 0)) for u in (0, 1) for i in range(3)
    ]
    left = [1, 2, 2]
    right = left.copy()
    n = 8
    for i, row in enumerate(mat):
        for j, x in enumerate(row):
            if x:
                rr = int(x != 3)
                ss = int(x != 2)
                fixed.extend([(2 + i, n, rr), (5 + j, n, ss)])
                left[i] -= rr
                right[j] -= ss
                n += 1
    for i, k in enumerate(left + right, 2):
        for _ in range(k):
            fixed.append((i, n, 1))
            n += 1
    adj = [0] * n
    rd = [0] * n
    bd = [0] * n
    for u, v, col in fixed:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        d = rd if col else bd
        d[u] += 1
        d[v] += 1
    near = [(u, v) for u, v, c in fixed if c and (u, v) != (0, 1)]
    require(len(near) == 12, "factor-neighborhood optimizer")

    def conf(e, f):
        u, v = e
        x, y = f
        return bool(((1 << u) | (1 << v) | adj[u] | adj[v]) & ((1 << x) | (1 << y)))

    base = sum(conf(e, f) for i, e in enumerate(near) for f in near[:i])

    def legal(u, v):
        if adj[u] & (1 << v) or adj[u] & adj[v]:
            return False
        return all(not (adj[z] & adj[v]) for z in neighbors(adj[u]))

    def neighbors(mask):
        while mask:
            b = mask & -mask
            mask ^= b
            yield b.bit_length() - 1

    opts = []
    for u in range(8, n):
        for v in range(8, u):
            if legal(u, v):
                gain = sum(
                    not conf(e, f) for e in near if u in e for f in near if v in f
                )
                if gain:
                    opts.append((gain, u, v))
    opts.sort(reverse=True)

    # For each pair of red outer edges, the only new leaf-to-leaf connector has its two specific leaves.
    def dfs(i, val, witness):
        nonlocal best, ans
        if val > best:
            best = val
            ans = (mat, fixed[:], witness)
        if val + suffix[i] <= best:
            return
        by = [[] for _ in range(n - 8)]
        usable = []
        for j in range(i, len(opts)):
            gain, u, v = opts[j]
            if (rd[u] >= 2 or rd[v] >= 2) and (bd[u] >= 2 or bd[v] >= 2):
                continue
            if legal(u, v):
                by[u - 8].append(gain)
                by[v - 8].append(gain)
                usable.append(j)
        maxgain = (
            sum(sum(z[: 4 - rd[8 + t] - bd[8 + t]]) for t, z in enumerate(by)) // 2
        )
        if val + maxgain <= best:
            return
        for j in usable:
            if val + suffix[j] <= best:
                return
            gain, u, v = opts[j]
            if not legal(u, v):
                continue
            for c, d in [(1, rd), (0, bd)]:
                if max(d[u], d[v]) >= 2:
                    continue
                adj[u] |= 1 << v
                adj[v] |= 1 << u
                d[u] += 1
                d[v] += 1
                dfs(j + 1, val + gain, witness + [(u, v, c)])
                d[u] -= 1
                d[v] -= 1
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u

    suffix = [0] * (len(opts) + 1)
    for i in range(len(opts) - 1, -1, -1):
        suffix[i] = suffix[i + 1] + opts[i][0]
    ans = None
    dfs(0, base, [])
    return best, ans


def local_census():
    # A 1 denotes red, the color of the prescribed two-factor.
    base = [(0, 1, 1), (0, 2, 1), (0, 3, 0), (0, 4, 0), (1, 5, 1), (1, 6, 0), (1, 7, 0)]
    g5 = base + [
        (2, 8, 1),
        (7, 8, 1),
        (3, 9, 1),
        (6, 9, 1),
        (3, 10, 1),
        (7, 10, 1),
        (4, 11, 1),
        (5, 11, 0),
        (4, 12, 1),
        (6, 12, 1),
        (5, 13, 1),
        (12, 10, 0),
        (9, 8, 0),
        (13, 12, 0),
        (13, 8, 0),
        (11, 9, 0),
    ]
    group = (0, 1, 1, 2, 2)
    g6 = (
        base
        + [(2 + group[i], 8 + i, 1) for i in range(5)]
        + [(5 + group[i], 13 + i, 1) for i in range(5)]
    )
    crosses = ((0, 2, 4), (0, 1, 3), (4,), (2, 3), (1, 4))
    g6.extend(
        (8 + i, 13 + j, int((i, j) in ((0, 4), (1, 0))))
        for i, row in enumerate(crosses)
        for j in row
    )
    witnesses = {}
    for data, g, target in ((g5, 5, 43), (g6, 6, 26)):
        es = [edge(a, b) for a, b, _ in data]
        n = 1 + max(max(e) for e in es)
        adj = adjacency(n, es)
        require(girth(adj) == g, "sharp-neighborhood census")
        for color in range(2):
            require(
                (
                    all(
                        sum(v in (a, b) for a, b, c in data if c == color) <= 2
                        for v in range(n)
                    )
                ),
                "sharp-neighborhood census",
            )
        J = conflicts(adj, [e for e, (_, _, color) in zip(es, data) if color])
        N = J[0]
        twice_count = sum(len(J[i] & N) for i in N)
        require(len(N) == 12 and twice_count == 2 * target, "sharp-neighborhood census")
        witnesses[str(g)] = twice_count // 2
    mats = list(templates())
    require(len(mats) == 6128, "sharp-neighborhood census")
    for mat in mats:
        upper, witness = optimize(mat, 43)
        require(upper == 43 and witness is None, "sharp-neighborhood census")
    require(sum([3, 3, 2, 2, 2]) == 12, "sharp-neighborhood census")
    require(
        (
            min(
                sum(d * (d - 1) // 2 for d in row)
                for row in product(range(4), repeat=5)
                if sum(row) == 12
            )
            == 9
        ),
        "sharp-neighborhood census",
    )
    print("  girth 5: 6128 templates, maximum 43; girth 6: maximum 26; girth >=7: 15")
    return dict(
        girth_five_matrices=len(mats),
        sharp_witnesses=witnesses,
        girth_at_least_seven=1 + 2 * (5 + 2),
    )


def odd_residual(n):
    require(n >= 5 and n % 2, "critical odd-cycle construction")
    host = [edge(i, (i + 1) % n) for i in range(n)]
    sites = []
    groups = []
    for i in range(n):
        row = []
        for j in range(2):
            f = (i, n + 2 * i + j)
            host.append(f)
            if i or j:
                row.append(len(sites))
                sites.append(f)
        groups.append(row)
    J = conflicts(adjacency(3 * n, host), sites)
    require(
        (
            all(
                j in J[i]
                if (sites[i][0] - sites[j][0]) % n in (0, 1, n - 1)
                else j not in J[i]
                for i, j in combinations(range(len(sites)), 2)
            )
        ),
        "critical odd-cycle construction",
    )

    # Two independent sets from each of two even paths after deleting one entire group.
    def deletion(h):
        masks = [[] for _ in range(n)]
        for offset, missing in ((0, 0), (2, sites[h][0])):
            for step in range(1, n):
                masks[(missing + step) % n].append(offset + (step % 2))
        colors = [-1] * len(sites)
        for i, row in enumerate(groups):
            live = [v for v in row if v != h]
            require(len(live) == len(masks[i]), "critical odd-cycle construction")
            for v, c in zip(live, masks[i]):
                colors[v] = c
        require(
            all(colors[u] != colors[v] for u in range(len(J)) for v in J[u]),
            "critical odd-cycle construction",
        )
        return tuple(colors)

    for h in range(len(sites)):
        deletion(h)
    d = [0] * (3 * n)
    for u, v in sites:
        d[u] += 1
        d[v] += 1
    require(
        max(d[u] + d[v] - int((u, v) in sites) for u, v in host) == 4,
        "critical odd-cycle construction",
    )
    return J, deletion(0)


def slide_census(J, start):
    states = {start: 0}
    adj = []
    queue = deque([start])
    while queue:
        state = queue.popleft()
        x = state.index(-1)
        moves = {}
        for c in range(4):
            sites = [v for v in J[x] if state[v] == c]
            if len(sites) != 1:
                continue
            y = sites[0]
            s = list(state)
            s[x] = c
            s[y] = -1
            s = tuple(s)
            if s not in states:
                states[s] = len(states)
                queue.append(s)
            moves[c] = states[s]
        adj.append(moves)
    V = len(adj)
    E = sum(map(len, adj)) // 2
    faces = 0
    for a, b in combinations(range(4), 2):
        seen = set()
        for v in range(V):
            if v in seen:
                continue
            seen.add(v)
            todo = [v]
            cyclic = True
            while todo:
                z = todo.pop()
                cyclic = cyclic and a in adj[z] and b in adj[z]
                for c in (a, b):
                    w = adj[z].get(c)
                    if w is not None and w not in seen:
                        seen.add(w)
                        todo.append(w)
            faces += int(cyclic)
    return V, E, faces


def controls_residual():
    components = {}
    for n in (5, 7, 9, 15, 31):
        J, s = odd_residual(n)
        if n <= 7:
            v, e, f2 = slide_census(J, s)
            require(15 * (e - v - f2) >= 2 * v, "slide surplus or tree expectation")
            components[str(n)] = (v, e, f2)
            print("  odd cycle length %d: (V,E,F2) = %s" % (n, (v, e, f2)))
    require(Fraction(2, 15) > Fraction(27, 323), "slide surplus or tree expectation")
    # Explicit tree moment: sites in the root neighborhood read all their own neighbors.
    physical = [(0, 1)]
    red = [True]
    work = [(0, True, 0), (1, True, 0)]
    nn = 2
    for v, parent_red, depth in work:
        if depth == 5:
            continue
        for colour in [True] * (2 - int(parent_red)) + [False] * (1 + int(parent_red)):
            physical.append((v, nn))
            red.append(colour)
            work.append((nn, colour, depth + 1))
            nn += 1
    fg = [e for e, c in zip(physical, red) if c]
    J = conflicts(adjacency(nn, physical), fg)
    N = sorted(J[0])
    require(len(N) == 12, "slide surplus or tree expectation")
    total = Fraction()
    for k in range(2, len(N) + 1):
        for row in combinations(N, k):
            if any(b in J[a] for a, b in combinations(row, 2)):
                continue
            union = set().union(*(J[a] for a in row))
            total += (
                (-1) ** k * Fraction(1, 10 ** (k - 1)) * Fraction(9, 10) ** len(union)
            )
    bound = Fraction(51, 10) * Fraction(9, 10) ** 12
    require(0 < total < bound < 3, "slide surplus or tree expectation")
    print("  iid ten-color tree saving =", total)
    return components, str(total)


def test_messages():
    # Direct pointwise check on actual cores, allowing repeated physical
    # vertices in a short unfolding. Independence is unnecessary for this check.
    name, n, edges, g = cages()[1]
    edges = sorted(edges)
    adj = adjacency(n, edges)
    J = conflicts(adj, edges)
    _, tails = factors_and_tails(n, edges)
    index = {e: i for i, e in enumerate(edges)}
    tail = {i: v for v, row in enumerate(tails) for i in row}
    rng = random.Random(271828)
    for trial in range(12):
        S = set()
        for a, b in tails:
            pick = rng.randrange(40)
            if pick < 19:
                S.add(a)
            elif pick < 38:
                S.add(b)
        if trial % 2:
            S = set(range(len(edges))) - S
        k = 3 + trial % 4
        C = core(J, S, k)
        if not C:
            continue
        d = [sum(index[edge(v, w)] in C for w in adj[v]) for v in range(n)]
        m = max(d)
        p = Fraction(21 if trial % 2 else 19, 40)

        @lru_cache(None)
        def branch(u, v, s, height):
            i = index[edge(u, v)]
            h = int(i in S)
            o = int(tail[i] == v)
            children = sorted(adj[v] - {u})
            if height == 0:
                a = (3 - h if o else 2) if p <= Fraction(1, 2) else 3
                B = (8 if o else 7) if p <= Fraction(1, 2) else 9
                out = (a, a, B)
            else:
                bits = [index[edge(v, w)] in S for w in children]
                c = min(m, h + sum(bits))
                child = [branch(v, w, c, height - 1) for w in children]
                lo = sum(y[0] for y in child)
                hi = sum(y[1] for y in child)
                grants = tuple(sorted(y[2] for keep, y in zip(bits, child) if keep))
                out = responses(k, m, h, lo, hi, grants)[s]
            actual = sum(index[edge(v, w)] in C for w in children)
            Bactual = sum(d[w] - int(index[edge(v, w)] in C) for w in children)
            if d[u] <= s:
                require(
                    actual <= out[1] and Bactual <= out[2],
                    "branch inequality on an explicit core",
                )
            if d[u] <= max(0, s - 1):
                require(actual <= out[0], "branch inequality on an explicit core")
            return out

        for v in range(n):
            for w in adj[v]:
                branch(v, w, m, 3)
    # The regularization proof also covers high-girth nonregular graphs.
    for n in (7, 9, 13):
        edges = []
        v = 5
        for a, b in combinations(range(5), 2):
            path = [a] + list(range(v, v + n - 1)) + [b]
            v += n - 1
            edges.extend(edge(x, y) for x, y in zip(path, path[1:]))
        adj = adjacency(v, edges)
        require(girth(adj) == 3 * n, "branch inequality on an explicit core")
        require(
            greedy_coloring(conflicts(adj, edges), range(len(edges))) <= 18,
            "branch inequality on an explicit core",
        )


def check_first_layer():
    """Enumerate independent fair coins on an actual two-level star."""
    for kind, cases in (
        ("oriented", ((9, 2), (9, 3), (10, 3))),
        ("factor", ((4, 1), (4, 2), (5, 2))),
    ):
        # The edge to vertex v is indexed by v-1. The root is vertex zero.
        parents = [0] * 4 + [v for v in range(1, 5) for _ in range(3)]
        types = [0, 0, 1, 1]
        for o in types[:4]:
            if kind == "oriented":
                types.extend((0, o, 1))
            else:
                types.extend((1, 0, 0) if o else (1, 1, 0))
        coins = defaultdict(list)
        for e, (parent, o) in enumerate(zip(parents, types)):
            if kind == "oriented":
                tail = e + 1 if o else parent
                coins[tail].append(e)
            elif o:
                coins[e].append(e)
        hits = dict.fromkeys(cases, 0)
        for tosses in product(range(2), repeat=len(coins)):
            bits = [0] * 16
            for bit, edges_at_coin in zip(tosses, coins.values()):
                bits[edges_at_coin[0]] = bit
                if len(edges_at_coin) == 2:
                    bits[edges_at_coin[1]] = 1 - bit
            for k, m in cases:
                upper = []
                next_level = []
                for i in range(4):
                    indices = range(4 + 3 * i, 7 + 3 * i)
                    if kind == "oriented":
                        a = [(3 - bits[e] if types[e] else 2) for e in indices]
                        b = [(8 if types[e] else 7) for e in indices]
                    else:
                        a = [2 - types[e] for e in indices]
                        b = [6] * 3
                    # Direct subset test, with no sorting or convolution.
                    feasible = [0]
                    selected = [j for j, e in enumerate(indices) if bits[e]]
                    for size in range(1, len(selected) + 1):
                        for subset in combinations(selected, size):
                            if all(m + size + sum(a) - 1 + b[j] >= k for j in subset):
                                feasible.append(size)
                    upper.append(max(feasible))
                    next_level.append(sum(a))
                hits[k, m] += (
                    sum(
                        bits[i] and m - 1 + sum(upper) + next_level[i] >= k
                        for i in range(4)
                    )
                    >= m
                )
        for k, m in cases:
            direct = Fraction(hits[k, m], 2 ** len(coins))
            optimized = root_probabilities(k, Fraction(1, 2), m, (1,), kind)[1]
            require(direct == optimized, (kind, k, m, direct, optimized))
    print("  two-level independent-coin enumeration agrees with the root calculation")


def degeneracy_certificates():
    certificates = []
    rows = [
        (
            "20 colors",
            9,
            [(10, Fraction(1, 2), 2)],
            "oriented",
            Fraction(3, 1000),
            2591868,
        ),
        (
            "19 colors",
            12,
            [(9, Fraction(19, 40), 1), (10, Fraction(21, 40), 1)],
            "oriented",
            Fraction(13, 250),
            51553195,
        ),
        (
            "18 colors",
            18,
            [(8, Fraction(56, 125), 1), (10, Fraction(69, 125), 1)],
            "oriented",
            Fraction(1, 1250),
            797635,
        ),
        (
            "10 on a prescribed factor",
            61,
            [(5, Fraction(1, 2), 2)],
            "factor",
            Fraction(5, 8),
            621910201,
        ),
    ]
    for label, j, params, kind, bound, reported_ceiling in rows:
        dplus = 2 * 3 ** (2 * j + 2) - 1
        heights = (11, j) if label == "19 colors" else (j,)
        total = {height: Fraction() for height in heights}
        summands = []
        for k, p, mult in params:
            top = 2 if kind == "factor" else (3 if p <= Fraction(1, 2) else 4)
            for m in range((k + 5) // 6, top + 1):
                for height, mass in root_probabilities(k, p, m, heights, kind).items():
                    total[height] += mult * mass
                    if height == j:
                        summands.append(
                            dict(
                                k=k,
                                p=str(p),
                                m=m,
                                multiplicity=mult,
                                root_probability_upper=str(mass),
                            )
                        )
        if 11 in total:
            at25 = 3 * (2 * 3**24 - 1) * total[11]
            print(
                "  vertex-rooted degeneracy budget at girth 25 lies between",
                at25 // 1,
                "and",
                at25 // 1 + 1,
            )
            require(at25 > 1, "vertex-rooted local-lemma budget")
        verified = 3 * dplus * total[j]
        require(0 < verified < bound < 1, (label, verified, bound))
        rounded = ceil_div(verified.numerator * 10**9, verified.denominator)
        require(rounded == reported_ceiling, "vertex-rooted local-lemma budget")
        certificates.append(
            dict(
                conclusion=label,
                model=kind,
                girth=2 * j + 3,
                height=j,
                dependency_count_including_self=dplus,
                root_terms=summands,
                three_D_P_upper=str(verified),
                billionths_rounded_up=rounded,
                strict_bound=str(bound),
            )
        )
        print(
            "  %s: girth %d, 3*D*P <= %d/10^9 < %s"
            % (label, 2 * j + 3, rounded, bound),
            flush=True,
        )
    return certificates


@lru_cache(maxsize=70000)
def subset_responses(k, m, h, high, low, positive):
    d = len(positive)
    cap = h + d
    # m is the natural cap. A concrete pattern exceeding it is impossible.
    # Omitting an available child replaces its L bound by O; the loss is L - O.
    table = []
    for a in range(d + 1):
        for C in combinations(range(d), a):
            lost = sum(positive[i][0] for i in range(d) if i not in C)
            B = min((positive[i][1] for i in C), default=0)
            table.append((a, lost, B))
    out = []
    for flag in (0, h):
        V = []
        for s in range(m + 1):
            best = 0
            bmax = 0
            for a, lost, br in table:
                b = high if flag + a == cap else low - lost
                if a and s + a + b - 1 + br < k:
                    continue
                if a > best:
                    best = a
                if b > bmax:
                    bmax = b
            V.append((best, bmax))
        out.append(V)
    off, on = out
    return tuple(
        (off[max(0, s - 1)][0], on[max(0, s - 1)][0], on[s][0], on[s][1])
        for s in range(m + 1)
    )


def subset_step(X, p, k, m, kind, q2):
    rows = {}
    for (s, o, h), tab in X.items():
        r = defaultdict(int)
        for (off, lo, hi, b), w in tab.items():
            r[hi, lo, (lo - off, b) if h else None] += w
        rows[s, o, h] = r
    Y = {}
    for o, h in product(range(2), repeat=2):
        if kind == "factor" and not o and h:
            for s in range(m + 1):
                Y[s, o, h] = {(0, 0, 0, 0): Q}
            continue
        groups = defaultdict(Fraction)
        for dirs, bits, pr in (
            factor_patterns(o, p) if kind == "factor" else patterns(o, h, p, q2)
        ):
            groups[tuple(sorted(zip(dirs, bits)))] += pr
        total = [defaultdict(int) for _ in range(m + 1)]
        for tag, pr in groups.items():
            cap = h + sum(b for o, b in tag)
            require(cap <= m, "nextstep: cap <= m")
            l, r, t = [rows[cap, o, b] for o, b in tag]
            gh = defaultdict(int)
            for (u, v, g), w in l.items():
                for (U, V, G), z in r.items():
                    gh[
                        u + U, v + V, tuple(sorted(x for x in (g, G) if x is not None))
                    ] += w * z
            allg = defaultdict(int)
            for (u, v, g), w in gh.items():
                for (U, V, G), z in t.items():
                    allg[
                        u + U, v + V, tuple(sorted(g + (G,))) if G is not None else g
                    ] += w * z
            acc = [defaultdict(int) for _ in total]
            for (u, v, g), w in allg.items():
                for tar, key in zip(acc, subset_responses(k, m, h, u, v, g)):
                    tar[key] += w
            den = Q**2 * pr.denominator
            for tar, src in zip(total, acc):
                for key, w in src.items():
                    tar[key] += ceil_div(w * pr.numerator, den)
        for s, row in enumerate(total):
            Y[s, o, h] = row
    return Y


def project(X):
    res = {}
    for loc, row in X.items():
        r = defaultdict(int)
        for (o, l, a, b), w in row.items():
            r[l, a, b] += w
        res[loc] = r
    return res


def mass_add(rows):
    mult = 1
    for coeff, r in rows:
        mult = mult * coeff.denominator // gcd(mult, coeff.denominator)
    total = defaultdict(int)
    for coeff, r in rows:
        weight = coeff.numerator * (mult // coeff.denominator)
        for key, n in r.items():
            total[key] += n * weight
    return dict(total), mult


def half_rows(x, p, m, k, o, kind, q2):
    rows = {}
    groups = defaultdict(Fraction)
    for dirs, bits, q in (
        patterns(o, 1, p, q2) if kind == "oriented" else factor_patterns(1, p)
    ):
        groups[tuple(sorted(zip(dirs, bits)))] += q
    for s in range(1, m + 1):
        a = s - 1
        parts = []
        for tag, q in groups.items():
            if sum(b for _, b in tag) < a:
                continue
            items = []
            for t, b in tag:
                R = defaultdict(int)
                for (_, A, B), w in x[s, t, b].items():
                    R[A, B if b else -1] += w
                items.append(R)
            temp = defaultdict(int)
            # First two child sums need only keep the a largest eligible scores.
            pair = defaultdict(int)
            for (u, b), w in items[0].items():
                for (v, c), z in items[1].items():
                    pair[u + v, tuple(sorted((b, c), reverse=True)[:a])] += w * z
            for (u, bs), w in pair.items():
                for (v, c), z in items[2].items():
                    bsum = u + v
                    minimum = (
                        k + 1 - a - bsum - sorted(bs + (c,), reverse=True)[a - 1]
                        if a
                        else 0
                    )
                    temp[bsum, max(0, minimum)] += w * z
            parts.append((q, temp))
        sums, den = mass_add(parts)
        for z in range(1, m + 1):
            r = defaultdict(int)
            for (b, least), w in sums.items():
                if least <= z:
                    r[b] += w
            rows[s, z] = (r, den)
    return rows


def root_bound(
    k,
    p0,
    survival,
    height,
    threshold,
    kind="oriented",
    refined=0,
    independent=False,
    maximum_load=None,
):
    """Probability conditional on the central rank, including its raw class probability."""
    p = p0 * survival
    q2 = max(Fraction(), 2 * p0 - 1) * survival**2
    natural = 2 if kind == "factor" else (3 if p0 <= Fraction(1, 2) else 4)
    m = natural if maximum_load is None else maximum_load
    require(not refined or m == natural, "refinement requires the natural load cap")
    state = {}
    for s, o, h in product(range(m + 1), range(2), range(2)):
        if kind == "factor":
            a, b = 2 - o, (5 if o else 4)
        elif p0 <= Fraction(1, 2):
            a = (3 - int(independent) * h) if o else 2
            b = 8 if o else 7
        else:
            a, b = 3, 9
        state[s, o, h] = {(a, a, a, b) if refined else (a, a, b): Q}
    for level in range(height):
        if level < refined:
            state = subset_step(state, p, k, m, kind, q2)
            if level + 1 == refined:
                state = project(state)
        else:
            state = step(state, p, k, m, kind, q2)
    left = half_rows(state, p, m, k, 1, kind, q2)
    right = left if kind == "factor" else half_rows(state, p, m, k, 0, kind, q2)
    probability = Fraction()
    for s, z in product(range(1, m + 1), repeat=2):
        xs, den_l = left[s, z]
        ys, den_r = right[z, s]
        target = threshold + 2 - s - z
        if independent or kind == "factor":
            mass = sum(
                u * v for a, u in xs.items() for b, v in ys.items() if a + b >= target
            )
        else:
            # Cover the slanted constraint by its minimal upper rectangles.
            corners = sorted((a, b) for a in xs for b in ys if a + b >= target)
            last_b = None
            mass = 0
            for a, b in corners:
                if last_b is not None and b >= last_b:
                    continue
                last_b = b
                mass += sum(w for i, w in xs.items() if i >= a) * sum(
                    w for i, w in ys.items() if i >= b
                )
        probability += Fraction(mass, den_l * den_r)
    return p0 * probability / Q**6


def covering_dependency(r, kind):
    return (3 if kind == "factor" else 4) * 3 ** (2 * r) - 2


def forest_pattern_checks():
    # All rank-bin joint laws and conditional physical patterns normalize exactly.
    for p0 in (Fraction(1, 5), Fraction(1, 2), Fraction(5237, 10000)):
        for f in (Fraction(1), Fraction(91, 100)):
            p = p0 * f
            q2 = max(0, 2 * p0 - 1) * f * f
            require(q2 <= p * p, "rank law or shared-frontier inequality")
            for o, h in product(range(2), repeat=2):
                cases = list(patterns(o, h, p, q2))
                require(
                    sum(w for _, _, w in cases) == 1,
                    "rank law or shared-frontier inequality",
                )
                require(
                    all(w > 0 for _, _, w in cases),
                    "rank law or shared-frontier inequality",
                )
    # Independently enumerate the rectangle bound under three shared tail pairs.
    for p, q2 in (
        (Fraction(1, 2), 0),
        (Fraction(2, 5), 0),
        (Fraction(3, 5), Fraction(1, 5)),
    ):
        pair = (1 - 2 * p + q2, p - q2, p - q2, q2)
        for a, b in product(range(4), repeat=2):
            joint = left = right = Fraction()
            for outcomes in product(range(4), repeat=3):
                w = pair[outcomes[0]] * pair[outcomes[1]] * pair[outcomes[2]]
                first = sum(x >> 1 for x in outcomes) >= a
                second = sum(x & 1 for x in outcomes) >= b
                joint += w * (first and second)
                left += w * first
                right += w * second
            require(joint <= left * right, "rank law or shared-frontier inequality")


def pointwise_control(adj, edges, J, tails, raw, k, m):
    """Compare the subset transfer and root inequalities with an actual global core."""
    kept = core(J, raw, k)
    if not kept:
        return 0
    index = {e: i for i, e in enumerate(edges)}
    tail = {i: v for v, row in enumerate(tails) for i in row}
    load = [sum(index[edge(v, w)] in kept for w in ns) for v, ns in enumerate(adj)]

    @lru_cache(None)
    def branch(u, v, s, height):
        site = index[edge(u, v)]
        h = int(site in raw)
        o = int(tail[site] == v)
        child = sorted(adj[v] - {u})
        if height == 0:
            a, b = (3 if o else 2, 8 if o else 7) if m == 3 else (3, 9)
            out = (a, a, a, b)
        else:
            tags = [int(index[edge(v, w)] in raw) for w in child]
            cap = h + sum(tags)
            subs = [branch(v, w, cap, height - 1) for w in child]
            extra = tuple(
                sorted(
                    (lo - off, B) for tag, (off, lo, hi, B) in zip(tags, subs) if tag
                )
            )
            out = subset_responses(
                k, m, h, sum(row[2] for row in subs), sum(row[1] for row in subs), extra
            )[s]
        actual = sum(index[edge(v, w)] in kept for w in child)
        B = sum(load[w] - int(index[edge(v, w)] in kept) for w in child)
        if load[u] <= s:
            require(
                actual <= out[2] and B <= out[3], "pointwise bound on a realized core"
            )
        if load[u] <= max(0, s - 1):
            require(actual <= out[1], "pointwise bound on a realized core")
            if site not in kept:
                require(actual <= out[0], "pointwise bound on a realized core")
        return out

    for i in kept:
        u, v = edges[i]
        V = []
        for a, b in ((u, v), (v, u)):
            children = sorted(adj[a] - {b})
            rows = [branch(a, w, load[a], 2) for w in children]
            grants = sorted(
                (row[3] for w, row in zip(children, rows) if index[edge(a, w)] in raw),
                reverse=True,
            )
            count = load[a] - 1
            val = sum(row[2] for row in rows)
            require(count <= len(grants), "pointwise bound on a realized core")
            require(
                not count or load[b] + count + val - 1 + grants[count - 1] >= k,
                "pointwise bound on a realized core",
            )
            V.append(val)
        require(
            load[u] + load[v] - 2 + sum(V) >= len(J[i] & kept),
            "pointwise bound on a realized core",
        )
    return len(kept)


def fixture_checks():
    graphs = cages()
    blow = sorted(
        {
            edge(2 * i + a, 2 * ((i + 1) % 5) + b)
            for i, a, b in product(range(5), range(2), range(2))
        }
    )
    graphs.insert(0, ("C5 blow-up", 10, blow, 4))
    for multi in (False, True):
        n, es = quartic_block_graph(multi)
        graphs.append(("G" + str(n), n, es, 4))
    for n in (28, 60, 100):
        rng = random.Random(1705 + n)
        base = {edge(i, (i + 1) % n) for i in range(n)}
        while True:
            perm = rng.sample(range(n), n)
            other = {edge(perm[i - 1], perm[i]) for i in range(n)}
            if base.isdisjoint(other):
                break
        graphs.append(("random " + str(n), n, base | other, None))
    rng = random.Random(317053)
    for name, n, es, g0 in graphs:
        es = sorted(es)
        adj = adjacency(n, es)
        g = girth(adj)
        require(
            g and (not g0 or g == g0) and all(len(row) == 4 for row in adj),
            "edge-rooted finite graph control",
        )
        J = conflicts(adj, es)
        factors, tails = factors_and_tails(n, es)
        sites = set(range(len(es)))
        colored = greedy_coloring(J, sites)
        if name == "C5 blow-up":
            require(
                colored == 20 and all(len(row) == 19 for row in J),
                "edge-rooted finite graph control",
            )
        if g >= 5:
            require(
                all(len(J[e] & F) == 12 for F in factors for e in F),
                "edge-rooted finite graph control",
            )
        hits = 0
        for trial in range(5):
            # Distinct outgoing classes obtained by points half a circle apart.
            # Test two-, three-, four- and five-class partitions.
            weights = (
                (19, 21),
                (14, 14, 12),
                (14, 13, 13),
                (10, 10, 10, 10),
                (8, 8, 8, 8, 8),
            )[trial]
            groups = [set() for w in weights]
            for a, b in tails:
                x = rng.randrange(40)
                for i, pos in ((a, x), (b, (x + 20) % 40)):
                    endpoint = 0
                    for c, weight in enumerate(weights):
                        endpoint += weight
                        if pos < endpoint:
                            groups[c].add(i)
                            break
            for c, S in enumerate(groups):
                d = [
                    sum(i in S for i in range(len(es)) if v in es[i]) for v in range(n)
                ]
                for i in S:
                    a, b = es[i]
                    upper = sum(d[x] for x in adj[a] - {b}) + sum(
                        d[x] for x in adj[b] - {a}
                    )
                    require(len(J[i] & S) <= upper, "edge-rooted finite graph control")
                    if g >= 5:
                        require(
                            len(J[i] & S) == upper, "edge-rooted finite graph control"
                        )
                m = 3 if weights[c] <= 20 else 4
                require(max(d) <= m, "edge-rooted finite graph control")
                if m == 3:
                    require(
                        (
                            all(
                                d[a] + d[b] - int(i in S) <= 5
                                for i, (a, b) in enumerate(es)
                            )
                        ),
                        "edge-rooted finite graph control",
                    )
                if trial <= 1:
                    hits += pointwise_control(adj, es, J, tails, S, 4 + c, m)
        require(hits, "edge-rooted finite graph control")
        print(
            "  %-12s n=%3d  girth=%d  checked coloring=%2d  rooted core checks=%d"
            % (name, n, g, colored, hits)
        )


def small_obstructions():
    # Two trees of selected spokes create K6 even when every selected load is three.
    es = [(0, 1)] + [(0, i) for i in (2, 3, 4)] + [(1, i) for i in (5, 6, 7)]
    selected = es[1:]
    J = conflicts(adjacency(8, es), selected)
    require(all(len(row) == 5 for row in J), "small conflict-graph obstruction")
    # Saturate each neighbor of a square edge locally; its conflict degree is 23.
    es = [(0, 1), (1, 2), (2, 3), (0, 3)]
    for v in range(4):
        es.extend((v, 4 + 2 * v + i) for i in range(2))
    for v in range(4, 12):
        es.extend((v, 12 + 3 * (v - 4) + i) for i in range(3))
    require(
        len(conflicts(adjacency(36, es), es)[0]) == 23,
        "small conflict-graph obstruction",
    )
    bow = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]
    a = adjacency(5, bow)
    require(
        [
            c
            for c in combinations(range(5), 3)
            if all(y in a[x] for x, y in combinations(c, 2))
        ]
        == [(0, 1, 2), (0, 3, 4)],
        "intersecting triangles",
    )
    require(
        all(len(a[x] & a[y]) <= 2 for x, y in combinations(range(5), 2)),
        "small conflict-graph obstruction",
    )
    require(
        (
            all(
                sum(edge(x, y) in bow for x, y in combinations(S, 2)) < 5
                for S in combinations(range(5), 4)
            )
        ),
        "small conflict-graph obstruction",
    )
    # Every odd cycle of length >=5 maps to C5 by 2-step backtracks.
    for n in range(5, 30, 2):
        mapping = [0, 1, 2, 3, 4] + [x for _ in range((n - 5) // 2) for x in (0, 4)]
        pairs = [{i, (i + 2) % 5} for i in mapping]
        require(
            all(not (pairs[i - 1] & pairs[i]) for i in range(n)),
            "small conflict-graph obstruction",
        )


def exact_tree_loads():
    """Exact subset DP on small physical trees, checked by independent direct enumeration."""
    es = [
        (0, 1),
        (0, 2),
        (0, 3),
        (0, 4),
        (1, 5),
        (1, 6),
        (1, 7),
        (2, 8),
        (2, 9),
        (5, 10),
    ]
    adj = adjacency(11, es)
    J = conflicts(adj, es)
    index = {e: i for i, e in enumerate(es)}
    rng = random.Random(348189)
    for trial in range(24):
        raw = {i for i in range(len(es)) if rng.randrange(5)} | {0}
        target = {0: trial % 7, 1: 2 + trial % 3, 4: 3}
        limit = 3 + trial % 4

        @lru_cache(None)
        def table(u, v, parent_bit, parent_load):
            children = sorted(adj[v] - {u})
            ids = [index[edge(v, w)] for w in children]
            counts = defaultdict(int)
            options = [(1,) if i == 0 else (0, 1) if i in raw else (0,) for i in ids]
            for active in product(*options):
                a = sum(active)
                load = parent_bit + a
                if u >= 0 and parent_load + a > limit:
                    continue
                branches = [table(v, w, t, load) for w, t in zip(children, active)]
                for outcome in product(*(row.items() for row in branches)):
                    b = sum(key[0] for key, n in outcome)
                    if any(
                        t and parent_load + a + b - 1 + key[1] < target.get(i, 0)
                        for t, i, (key, n) in zip(active, ids, outcome)
                    ):
                        continue
                    ways = 1
                    for key, n in outcome:
                        ways *= n
                    counts[a, b] += ways
            return counts

        total = sum(table(-1, 0, 0, 0).values())
        brute = 0
        for subset in product((0, 1), repeat=len(raw) - 1):
            S = {i for i, bit in zip(sorted(raw - {0}), subset) if bit} | {0}
            degrees = [sum(v in es[i] for i in S) for v in range(11)]
            if all(
                degrees[a] + degrees[b] - int(i in S) <= limit
                for i, (a, b) in enumerate(es)
            ):
                brute += all(len(J[i] & S) >= k for i, k in target.items() if i in S)
        require(total == brute, (trial, total, brute))
    print(
        "  exact load-constrained subset counts agree in 24 tree instances", flush=True
    )


def model_screens():
    """Evaluate the full-scope local lemma envelopes on the listed palette splits."""
    budgets = {}
    F = Fraction
    models = (
        ("7+7+6", ((7, F(7, 20)), (7, F(7, 20)), (6, F(3, 10))), "oriented"),
        ("7+6+6", ((7, F(7, 19)), (6, F(6, 19)), (6, F(6, 19))), "oriented"),
        ("6+6+6", ((6, F(1, 3)),) * 3, "oriented"),
        ("6+6+5", ((6, F(6, 17)), (6, F(6, 17)), (5, F(5, 17))), "oriented"),
        ("5+5+5+5", ((5, F(1, 4)),) * 4, "oriented"),
        ("4+4+4+4+4", ((4, F(1, 5)),) * 5, "oriented"),
        ("factor 4+6", ((4, F(2, 5)), (6, F(3, 5))), "factor"),
    )
    memo = {}
    expected_floors = (
        18646074,
        158848526,
        600676348,
        1312177629,
        116464912,
        394381715,
        85481796,
    )
    for (name, classes, kind), expected in zip(models, expected_floors):
        total = Fraction()
        for k, p in classes:
            threshold = k + (k >= 5 or kind == "factor")
            key = (k, p, kind, threshold)
            if key not in memo:
                memo[key] = root_bound(k, p, F(1), 7, threshold, kind)
            total += memo[key]
        bound = F(68, 25) * covering_dependency(8, kind) * total
        require(bound // 1 == expected, (name, bound, expected))
        budgets[name] = dict(floor=expected, scaled_budget=str(bound))
        print(
            "  depth 8  %-15s computed LLL budget in [%d,%d)"
            % (name, bound // 1, bound // 1 + 1),
            flush=True,
        )
    # Full-support variable counting versus the tangent-aware local lemma.
    for r in (8, 9, 12, 18):
        B = 2 * 3**r - 1
        T = 4 * 3**r - 2
        D = covering_dependency(r, "oriented")
        # B>=2; (1-1/B)**(B-1)<=1/2, so its sufficient threshold
        # (1-1/B)**(B-1)/(B*T) is <= 1/(2*B*T) < 25/(68*D).
        require(50 * B * T > 68 * D, "full-scope variable threshold")

    # Even girth 18 permits two disjoint half-depth-eight trees.
    first_bin = (
        2
        * Fraction(50, 10000)
        * covering_dependency(8, "oriented")
        * root_bound(10, Fraction(1, 2), Fraction(1), 7, 10, independent=True)
    )
    require(170 < first_bin < 171, "girth-18 first rank interval")
    return dict(palette_budgets=budgets, girth_18_first_bin_DP=str(first_bin))


def calculate_row(case):
    """Compute one root probability for the ordered reduction in the parent process."""
    label, k, p, j, tick, threshold, refined, kind, independent, weight = case
    prob = root_bound(
        k, p, 1 - Fraction(tick, 10000), j, threshold, kind, refined, independent
    )
    return prob


def routing_controls():
    # A quartic square has a large conflict neighborhood despite both connectivity conditions.
    _, n, incidences, _ = cages()[1]
    es = sorted((set(incidences) - {(0, 14), (1, 13)}) | {(0, 13), (1, 14)})
    adj = adjacency(n, es)
    require(all(len(row) == 4 for row in adj), "square witness or short-cycle region")
    require(girth(adj) == 4, "square witness or short-cycle region")
    require(all(x < n // 2 <= y for x, y in es), "square witness is bipartite")
    require(
        all(len(adj[a] & adj[b]) <= 2 for a, b in combinations(range(n), 2)),
        "square witness or short-cycle region",
    )
    i = es.index((0, 20))
    require(len(conflicts(adj, es)[i]) == 23, "square witness or short-cycle region")
    require(
        any((adj[x] - {0}) & (adj[20] - {0}) for x in adj[0] - {20}),
        "square witness or short-cycle region",
    )
    deletion_tests = 0
    for removed in combinations(range(n), 3):
        allowed = set(range(n)) - set(removed)
        seen = {min(allowed)}
        todo = list(seen)
        while todo:
            for w in (adj[todo.pop()] & allowed) - seen:
                seen.add(w)
                todo.append(w)
        require(seen == allowed, "square witness or short-cycle region")
        deletion_tests += 1
    disjoint_pairs = 0
    # Six unit augmentations between endpoint sets rule out any smaller cut
    # with an edge on each side. Antiparallel capacities model an undirected edge.
    for e, f in combinations(es, 2):
        if not set(e).isdisjoint(f):
            continue
        disjoint_pairs += 1
        cap = [dict.fromkeys(row, 1) for row in adj]
        for _ in range(6):
            parent = {v: -1 for v in e}
            todo = deque(e)
            target = None
            while todo and target is None:
                v = todo.popleft()
                for w, num in cap[v].items():
                    if num and w not in parent:
                        parent[w] = v
                        if w in f:
                            target = w
                            break
                        todo.append(w)
            require(target is not None, "square witness or short-cycle region")
            while parent[target] >= 0:
                v = parent[target]
                cap[v][target] -= 1
                cap[target][v] += 1
                target = v

    require(
        deletion_tests == 2600 and disjoint_pairs == 1170,
        "scope of the square connectivity checks",
    )
    # A triangle connected to a multicyclic region of large girth.
    es = [(0, 1), (1, 2), (0, 2)]
    end = 0
    for w in range(3, 19):
        es.append(edge(end, w))
        end = w
    free = 19
    for cycle_length in (24, 26):
        vertices = [end] + list(range(free, free + cycle_length - 1))
        free += cycle_length - 1
        es.extend(edge(vertices[i - 1], vertices[i]) for i in range(cycle_length))
        end = vertices[cycle_length // 2]
    adj = adjacency(free, es)
    dirty = set()
    for i, (a, b) in enumerate(es):
        seen = {a, b}
        queue = deque(((b, a, 0), (a, b, 0)))
        while queue and i not in dirty:
            u, v, level = queue.popleft()
            if level == 10:
                continue
            for w in adj[v] - {u}:
                if w in seen:
                    dirty.add(i)
                    break
                seen.add(w)
                queue.append((v, w, level + 1))
    vertices = set().union(*(set(es[i]) for i in dirty))
    require(3 <= len(dirty) < len(es), "square witness or short-cycle region")
    require(
        len([e for e in es if set(e) <= vertices]) == len(vertices),
        "square witness or short-cycle region",
    )
    v0 = min(vertices)
    seen = {v0}
    todo = [v0]
    while todo:
        for w in (adj[todo.pop()] & vertices) - seen:
            seen.add(w)
            todo.append(w)
    require(seen == vertices, "square witness or short-cycle region")
    require(
        greedy_coloring(conflicts(adj, es), dirty) <= 10,
        "square witness or short-cycle region",
    )
    print(
        "  quartic square of conflict degree 23 and mixed short/long-cycle fixture passed",
        flush=True,
    )

    return dict(
        square_site=[0, 20],
        conflict_degree=23,
        physical_vertices=n,
        triple_deletions=deletion_tests,
        disjoint_edge_flows=disjoint_pairs,
        flow_value=6,
        dirty_edges_in_triangle_fixture=len(dirty),
    )


def forest_and_density_checks():
    """Adversarial all-girth energy bounds and high-girth induced diamonds."""
    family = cages()
    blow = sorted(
        {
            edge(2 * i + a, 2 * ((i + 1) % 5) + b)
            for i, a, b in product(range(5), range(2), range(2))
        }
    )
    family.append(("blowup", 10, blow, 4))
    for multi in (False, True):
        n, es = quartic_block_graph(multi)
        family.append(("obstruction", n, es, 4))
    for n in (28, 60, 100):
        rng = random.Random(1705 + n)
        simple = {edge(i, (i + 1) % n) for i in range(n)}
        while True:
            order = rng.sample(range(n), n)
            other = {edge(order[i - 1], order[i]) for i in range(n)}
            if simple.isdisjoint(other):
                break
        family.append(("random", n, simple | other, 3))
    rng = random.Random(1933)
    density_examples = 0
    for _, n, es, g in family:
        es = sorted(es)
        adj = adjacency(n, es)
        J = conflicts(adj, es)
        inc = [{i for i, e in enumerate(es) if v in e} for v in range(n)]
        if g >= 5:
            for factor in factors_and_tails(n, es)[0]:
                ten_core = core(J, factor, 10)
                require(ten_core == factor and ten_core, "nonempty two-factor core")
                loads = [len(row & ten_core) for row in inc]
                internal = sum(
                    min(loads[es[i][0]], loads[es[i][1]]) >= 2 for i in ten_core
                )
                require(
                    max(loads) <= 3 and 5 * internal >= len(ten_core),
                    "internal edge density",
                )
                density_examples += 1
        for trial in range(10):
            if trial % 2:
                S = {i for i in range(len(es)) if rng.randrange(10) < 7}
            else:
                free = set(range(n))
                S = set()
                for center in rng.sample(range(n), n):
                    leaves = adj[center] & free
                    if center in free and leaves:
                        S.update(i for i in inc[center] if set(es[i]) <= free)
                        free -= leaves | {center}
            d = [len(row & S) for row in inc]
            sumdeg = sum(len(J[i] & S) for i in S)
            energy = sum((len(adj[v]) - 1) * d[v] * d[v] for v in range(n)) - sum(
                (d[u] - d[v]) ** 2 for u, v in es
            )
            weights = sum(
                3 * (d[es[i][0]] + d[es[i][1]]) - (d[es[i][0]] - d[es[i][1]]) ** 2
                for i in S
            )
            require(
                sumdeg <= energy <= weights,
                "degree energy, star forest or induced diamond",
            )
            if g >= 5:
                require(
                    sumdeg == energy, "degree energy, star forest or induced diamond"
                )
            if trial % 2 == 0:
                require(
                    weights <= 8 * len(S) and not core(J, S, 9),
                    "degree energy, star forest or induced diamond",
                )
            if g >= 7:
                for i in S:
                    u, v = es[i]
                    near = J[i] & S
                    if min(d[u], d[v]) < 2 or len(near) < 10:
                        continue
                    left = (inc[u] & S) - {i}
                    right = (inc[v] & S) - {i}
                    outer = near - left - right
                    require(
                        (
                            any(
                                (w in J[a]) != (w in J[b])
                                for a, b, w in product(left, right, outer)
                            )
                        ),
                        "degree energy, star forest or induced diamond",
                    )
    # Two base K4s, three leaf layers, paired centers in different base K4s.
    n = 32
    es = [(i, 8 + 8 * t + i) for i in range(8) for t in range(3)]
    S = set(range(len(es)))
    es += [(i, 4 + i) for i in range(4)]
    for t, h in product(range(3), (0, 4)):
        es.extend(
            (8 + 8 * t + a, 8 + 8 * t + b) for a, b in combinations(range(h, h + 4), 2)
        )
    adj = adjacency(n, es)
    require(
        all(len(row) == 4 for row in adj),
        "degree energy, star forest or induced diamond",
    )
    J = conflicts(adj, es)
    require(
        all(len(J[i] & S) == 8 for i in S),
        "degree energy, star forest or induced diamond",
    )
    require(greedy_coloring(J, S) <= 8, "degree energy, star forest or induced diamond")
    print(
        "  star forests, degree energies, local diamonds and an 8-regular core passed",
        flush=True,
    )

    require(density_examples > 0, "positive density controls")
    return dict(
        star_fixture_vertices=n,
        star_fixture_sites=len(S),
        regular_conflict_degree=8,
        positive_minimum_ten_examples=density_examples,
    )


def edge_certificates():
    specs = [
        (
            "20 colors, girth 19",
            8,
            "oriented",
            218973,
            [(10, Fraction(1, 2), 12, 0, [0, 50, 100, 200], 2)],
        ),
        (
            "19 colors, girth 25",
            11,
            "oriented",
            963337,
            [
                (9, Fraction(4763, 10000), 10, 9, [0, 4, 8, 13, 20, 30, 44, 64, 90], 1),
                (
                    10,
                    Fraction(5237, 10000),
                    11,
                    8,
                    [0, 4, 8, 13, 20, 30, 44, 64, 90],
                    1,
                ),
            ],
        ),
        (
            "18 colors, girth 37",
            17,
            "oriented",
            809372,
            [
                (8, Fraction(449, 1000), 9, 0, [0, 5, 10, 30, 80], 1),
                (10, Fraction(551, 1000), 11, 0, [0, 5, 10, 30, 80], 1),
            ],
        ),
        (
            "factor, girth 47",
            22,
            "factor",
            501032,
            [(5, Fraction(1, 2), 6, 0, [0], 2)],
        ),
        (
            "injective good root at any girth",
            9,
            "disjoint",
            1,
            [(10, Fraction(1, 2), 10, 0, [0], 2)],
        ),
    ]
    cases = []
    for label, j, kind, limit, classes in specs:
        for k, p, threshold, refined, ticks, mult in classes:
            for i, tick in enumerate(ticks):
                last = i + 1 == len(ticks)
                weight = mult * (
                    Fraction(1) if last else Fraction(ticks[i + 1] - tick, 10000)
                )
                cases.append(
                    (
                        label,
                        k,
                        p,
                        j,
                        tick,
                        threshold if last else k,
                        refined,
                        "oriented" if kind == "disjoint" else kind,
                        kind == "disjoint",
                        weight,
                    )
                )

    require(len(cases) == 34, "rank and palette summand count")
    print("Recomputing 34 exact rational edge-root bounds", flush=True)
    probabilities = defaultdict(Fraction)
    summands = []
    with ProcessPoolExecutor(max_workers=4) as pool:
        for case, probability in zip(cases, pool.map(calculate_row, cases)):
            label, k, p, j, tick, threshold, refined, kind, disjoint, weight = case
            require(probability > 0 and weight > 0, (label, k, tick))
            probabilities[label] += weight * probability
            summands.append(
                dict(
                    conclusion=label,
                    k=k,
                    marginal=str(p),
                    height=j,
                    cutoff=str(Fraction(tick, 10000)),
                    threshold=threshold,
                    refined_layers=refined,
                    independent_halves=disjoint or kind == "factor",
                    mixture_weight=str(weight),
                    root_probability_upper=str(probability),
                )
            )
    certificates = []
    for label, j, kind, expected, classes in specs:
        dependency = covering_dependency(j + 1, kind)
        budget = Fraction(68, 25) * dependency * probabilities[label]
        rounded = ceil_div(budget.numerator * 10**6, budget.denominator)
        require(0 < budget < 1 and rounded == expected, (label, rounded, expected))
        print("  %s: (68/25) D P <= %d/1000000" % (label, rounded), flush=True)
        certificates.append(
            dict(
                conclusion=label,
                half_depth=j + 1,
                dependency_including_self=dependency,
                event_probability_upper=str(probabilities[label]),
                scaled_budget=str(budget),
                millionths_rounded_up=rounded,
            )
        )
    return dict(certificates=certificates, rational_root_bounds=summands)


def main():
    print("Factor neighborhoods, odd cycles and vertex-rooted degeneracy", flush=True)
    census = local_census()
    plane = test_controls()
    components, tree_mean = controls_residual()
    test_messages()
    check_first_layer()
    degeneracy = degeneracy_certificates()
    print("Edge-rooted and arbitrary-girth controls", flush=True)
    forest_pattern_checks()
    small_obstructions()
    fixture_checks()
    exact_tree_loads()
    square = routing_controls()
    energy = forest_and_density_checks()
    screens = model_screens()
    edge_results = edge_certificates()
    summary = dict(
        point_mass_denominator=Q,
        edge_rooted=edge_results,
        certificates=degeneracy,
        factor_neighborhoods=census,
        ten_color_tree_expected_saving=tree_mean,
        projective_plane=plane,
        odd_cycle_slide_components_V_E_F2=components,
        method_comparisons=screens,
        short_cycle_controls=square,
        energy_controls=energy,
    )
    path = Path(__file__).with_name("verification_summary.json")
    path.write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print("PASS", flush=True)


if __name__ == "__main__":
    main()
