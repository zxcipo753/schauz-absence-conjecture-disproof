#!/usr/bin/env python3
"""Verify the finite certificates in the paper. Requires only Python 3.8+."""

from collections import deque
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from tempfile import TemporaryDirectory


def check(condition, message):
    if not condition:
        raise ValueError(message)


class Graph:
    """A simple graph on consecutive integers, with lexicographic edge order."""

    def __init__(self, order, pairs):
        self.order = order
        self.edges = sorted((min(u, v), max(u, v)) for u, v in pairs)
        self.adj = [[] for _ in range(order)]
        previous = None
        for u, v in self.edges:
            check(0 <= u < v < order and (u, v) != previous, "invalid simple edge")
            self.adj[u].append(v)
            self.adj[v].append(u)
            previous = (u, v)

    def connected(self, deleted=()):
        excluded = set(deleted)
        start = next((v for v in range(self.order) if v not in excluded), None)
        if start is None:
            return False
        seen = excluded | {start}
        stack = [start]
        while stack:
            for v in self.adj[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        return len(seen) == self.order

    def girth(self):
        """Breadth-first searches, pruned only at an established upper bound."""
        best = self.order + 1
        for start in range(self.order):
            distances = [-1] * self.order
            parents = [-1] * self.order
            distances[start] = 0
            queue = deque([start])
            while queue:
                u = queue.popleft()
                if 2 * distances[u] >= best:
                    continue
                for v in self.adj[u]:
                    if distances[v] == -1:
                        distances[v] = distances[u] + 1
                        parents[v] = u
                        queue.append(v)
                    elif parents[u] != v:
                        best = min(best, distances[u] + distances[v] + 1)
        return best if best <= self.order else None


def check_coloring(graph, pins, colors, palette, proper_vertices=True):
    check(len(pins) == graph.order and len(colors) == len(graph.edges), "color count")
    check(all(0 <= c < palette for c in pins), "vertex color outside palette")
    used = [1 << c for c in pins]
    for (u, v), c in zip(graph.edges, colors):
        check(not proper_vertices or pins[u] != pins[v], "adjacent vertex color conflict")
        check(0 <= c < palette, "edge color outside palette")
        bit = 1 << c
        check((used[u] | used[v]) & bit == 0, "edge color conflict")
        used[u] |= bit
        used[v] |= bit


def apex_graph(d):
    m = d // 2
    pairs = [(i, d + j) for i in range(d) for j in range(d)
             if i != j or i >= m]
    for i in range(m):
        pairs.extend([(i, 2 * d), (d + i, 2 * d)])
    return Graph(2 * d + 1, pairs)


def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class ApexOrientation:
    """Arcs point from a game to an incident game preferred at their common end."""

    def __init__(self, d):
        self.d = d
        self.graph = apex_graph(d)
        edges = self.graph.edges
        z = 2 * d
        stars = [[] for _ in range(z + 1)]
        residue = {}
        for i, (u, v) in enumerate(edges):
            stars[u].append(i)
            stars[v].append(i)
            if v != z:
                residue[i] = (v - d - u) % d
        ordered = []
        for u, star in enumerate(stars):
            if u == z:
                ordered.append(sorted(star))
            else:
                sign = 1 if u < d else -1
                ordered.append(sorted(star, key=lambda i: (i in residue, sign * residue.get(i, 0))))
        self.stars = [sum(1 << i for i in star) for star in stars]
        self.out = [0] * len(edges)
        self.predecessors = [0] * len(edges)
        for star in ordered:
            earlier = 0
            for i in star:
                self.out[i] |= earlier
                for j in bit_indices(earlier):
                    self.predecessors[j] |= 1 << i
                earlier |= 1 << i
        for i, (u, v) in enumerate(edges):
            expected = (self.stars[u] | self.stars[v]) ^ (1 << i)
            check(self.out[i] | self.predecessors[i] == expected, "missing line adjacency")
            check(self.out[i] & self.predecessors[i] == 0, "opposing arcs")
        self.max_outdegree = max(bin(row).count("1") for row in self.out)
        check(self.max_outdegree <= d, "outdegree exceeds degree bound")
        self.orders = [[i for i in ordered[u] if i in residue] for u in range(d)]
        self.residue = residue
        self.bipartite_cache = {}

    def bipartite_kernel(self, offered):
        if offered in self.bipartite_cache:
            return self.bipartite_cache[offered]
        free = list(range(self.d))
        position = [0] * self.d
        held = {}
        while free:
            u = free.pop()
            while position[u] < len(self.orders[u]):
                i = self.orders[u][position[u]]
                position[u] += 1
                if not (offered >> i) & 1:
                    continue
                v = self.graph.edges[i][1]
                old = held.get(v)
                if old is None or self.residue[i] > self.residue[old]:
                    if old is not None:
                        free.append(self.graph.edges[old][0])
                    held[v] = i
                    break
        result = sum(1 << i for i in held.values())
        self.bipartite_cache[offered] = result
        return result

    def kernel(self, offered):
        spokes = offered & self.stars[-1]
        first = spokes & -spokes
        rest = offered & ~self.stars[-1]
        if first:
            u = self.graph.edges[first.bit_length() - 1][0]
            rest &= ~self.stars[u]
        chosen = first | self.bipartite_kernel(rest)
        check(chosen & ~offered == 0, "kernel outside offer")
        absorbed = chosen
        for i in bit_indices(chosen):
            u, v = self.graph.edges[i]
            check(chosen & (self.stars[u] | self.stars[v]) == 1 << i, "kernel conflict")
            absorbed |= self.predecessors[i]
        check(offered & ~absorbed == 0, "kernel misses an offered edge")
        return chosen


def matching_capacities(graph, absences, rounds):
    neighbors = [sum(1 << v for v in row) for row in graph.adj]

    @lru_cache(None)
    def maximum(mask):
        if not mask:
            return 0
        bit = mask & -mask
        u = bit.bit_length() - 1
        rest = mask ^ bit
        best = maximum(rest)
        for v in bit_indices(neighbors[u] & rest):
            best = max(best, 1 + maximum(rest ^ (1 << v)))
        return best

    return [maximum(sum(1 << v for v, days in enumerate(absences) if c not in days))
            for c in range(1, rounds + 1)]


def small_schedules():
    results, exhaustions = [], []
    for d in (2, 4, 6):
        orientation = ApexOrientation(d)
        graph = orientation.graph
        all_edges = (1 << len(graph.edges)) - 1
        if d <= 4:
            for offered in range(all_edges + 1):
                orientation.kernel(offered)
            exhaustions.append(dict(degree=d, edge_subsets=all_edges + 1,
                                    line_edges=sum(bin(row).count("1") for row in orientation.out),
                                    maximum_outdegree=orientation.max_outdegree))
        if d == 2:
            continue
        proper = d == 6
        absent = [{1}] * d + [{2}] * d + [{3 if proper else 1}]
        check(not proper or all(absent[u].isdisjoint(absent[v]) for u, v in graph.edges),
              "adjacent absences coincide")
        check(all(len(row) == d for row in graph.adj), "incorrect regular degree")
        for size in range(d):
            check(all(graph.connected(removed) for removed in combinations(range(graph.order), size)),
                  "vertex separator smaller than d")
        check(not graph.connected(graph.adj[0]), "degree-size cut missing")
        cap = matching_capacities(graph, absent, d + 2)
        check(sum(cap) == len(graph.edges) - 1, "incorrect round capacities")
        remaining = all_edges
        season = []
        for day in range(1, d + 4):
            offered = remaining
            for v, days in enumerate(absent):
                if day in days:
                    offered &= ~orientation.stars[v]
            played = orientation.kernel(offered)
            season.append([graph.edges[i] for i in bit_indices(played)])
            remaining &= ~played
        check(remaining == 0 and bool(season[-1]), "incorrect schedule length")
        results.append(dict(degree=d, vertices=graph.order, edges=len(graph.edges),
                            t=1, disjoint=proper, vertex_connectivity=d, rounds=d + 3,
                            round_maxima_at_one_fewer=cap, capacity=sum(cap), schedule=season))
    return results, exhaustions


def smaller_family_checks():
    """Exhaust singleton prescriptions up to renaming the available rounds."""
    results = []
    for d, proper, expected_count in [(2, False, 51), (4, True, 623)]:
        graph = apex_graph(d)
        q = d + 2
        pins = [-1] * graph.order

        def assignments(vertex, names_used):
            if vertex == graph.order:
                yield tuple(pins)
                return
            forbidden = {pins[w] for w in graph.adj[vertex]} if proper else set()
            # Existing names and at most one new name, in order of first use.
            for c in range(min(q, names_used + 1)):
                if c not in forbidden:
                    pins[vertex] = c
                    yield from assignments(vertex + 1, max(names_used, c + 1))
                    pins[vertex] = -1

        count = 0
        for assignment in assignments(0, 0):
            colors = singleton_schedule(graph, assignment, q)
            check_coloring(graph, assignment, colors, q, proper_vertices=proper)
            count += 1
        check(count == expected_count, "singleton enumeration count")
        results.append(dict(degree=d, proper_only=proper, t=1, classes=count, rounds=q))
    return results


def singleton_schedule(graph, pins, q):
    """Find a fixed-prescription schedule by branching on the shortest edge list."""
    full = (1 << q) - 1
    used = [1 << c for c in pins]
    colors = [-1] * len(graph.edges)

    def extend(pending):
        if not pending:
            return True
        shortest = q + 1
        chosen, options = None, 0
        for i in pending:
            u, v = graph.edges[i]
            available = full & ~(used[u] | used[v])
            if not available:
                return False
            size = bin(available).count("1")
            if size < shortest:
                shortest, chosen, options = size, i, available
        u, v = graph.edges[chosen]
        rest = [i for i in pending if i != chosen]
        for c in bit_indices(options):
            bit = 1 << c
            colors[chosen] = c
            used[u] |= bit
            used[v] |= bit
            if extend(rest):
                return True
            used[u] ^= bit
            used[v] ^= bit
        colors[chosen] = -1
        return False

    check(extend(list(range(len(colors)))), "singleton schedule does not exist")
    return colors


def multiple_absences():
    """Check both critical degrees at several positive absence allowances."""
    results = []
    for t in (2, 3, 5):
        for proper in (False, True):
            d = (4 if proper else 2) * t + 2
            q = d + 2 * t
            orientation = ApexOrientation(d)
            graph = orientation.graph
            intervals = [set(range(j * t + 1, (j + 1) * t + 1)) for j in range(3)]
            absent = [intervals[0]] * d + [intervals[1]] * d + [intervals[2 if proper else 0]]
            if proper:
                check(all(absent[u].isdisjoint(absent[v]) for u, v in graph.edges),
                      "overlapping t-element prescription")
            all_edges = (1 << len(graph.edges)) - 1
            cross_matching = [(u, d + (u + 1) % d) for u in range(d)]
            check(set(cross_matching).issubset(graph.edges), "missing full cross matching")
            remaining = all_edges
            capacity = 0
            for day in range(1, q + 2):
                available = all_edges
                for v, days in enumerate(absent):
                    if day in days:
                        available &= ~orientation.stars[v]
                if day <= 2 * t:
                    check(available & ~orientation.stars[-1] == 0, "eligible nonspoke")
                    capacity += int(bool(available))
                elif day <= q:
                    check(all(day not in absent[u] and day not in absent[v]
                              for u, v in cross_matching), "unavailable cross matching")
                    capacity += d
                remaining &= ~orientation.kernel(remaining & available)
            check(remaining == 0 and len(graph.edges) - capacity == 1, "multi-absence gap")
            results.append(dict(degree=d, t=t, disjoint=proper,
                                capacity=capacity, edges=len(graph.edges), rounds=q + 1))
    return results


def bridge_kernels():
    """Check the two-center bridge strategy against the assembled line graph."""
    d = 5
    unit = ApexOrientation(d)
    width = len(unit.graph.edges)
    lobes = 2 * (d - 1)
    # Tree edge 0 joins the centers, followed by the two fans of d-1 bridges.
    tree_size = 1 + lobes
    tree_pairs = [(0, 1)]
    pairs = []
    for j in range(lobes):
        start = 2 + j * unit.graph.order
        tree_pairs.append((j // (d - 1), start + 2 * d))
        pairs.extend((start + u, start + v) for u, v in unit.graph.edges)
    pairs = tree_pairs + pairs
    graph = Graph(2 + lobes * unit.graph.order, pairs)
    check(graph.connected() and all(len(row) == d for row in graph.adj), "broken bridge tree")
    tree_mask = (1 << tree_size) - 1
    lobe_mask = (1 << width) - 1
    predecessors = [0] * len(pairs)
    out = [0] * len(pairs)
    stars = [0] * graph.order
    for i, (u, v) in enumerate(pairs):
        stars[u] |= 1 << i
        stars[v] |= 1 << i
    # Opposite residue orders at the two centers. All tree leaves have degree one.
    first_fan = list(range(1, d))
    second_fan = list(range(d, tree_size))
    for star in [[0] + first_fan, list(reversed(second_fan)) + [0]]:
        earlier = 0
        for i in star:
            out[i] |= earlier
            earlier |= 1 << i
    for j in range(lobes):
        shift = tree_size + j * width
        for i, row in enumerate(unit.out):
            out[shift + i] = row << shift
            if (unit.stars[-1] >> i) & 1:
                out[shift + i] |= 1 << (j + 1)
    for i, row in enumerate(out):
        for w in bit_indices(row):
            predecessors[w] |= 1 << i
    for i, (u, v) in enumerate(pairs):
        check((out[i] | predecessors[i]) == ((stars[u] | stars[v]) ^ (1 << i))
              and not (out[i] & predecessors[i]), "incorrect bridge orientation")
    max_out = max(bin(row).count("1") for row in out)
    check(max_out <= d, "bridge orientation outdegree")

    # The right center prefers any of its bridges to the central edge. The
    # left center prefers the central edge to all its bridges.
    for tree_offers in range(tree_mask + 1):
        right = next((i for i in reversed(second_fan) if tree_offers & (1 << i)), None)
        if right is None and tree_offers & 1:
            chosen_tree = 1
        else:
            left = next((i for i in first_fan if tree_offers & (1 << i)), None)
            chosen_tree = sum(1 << i for i in (left, right) if i is not None)
        for pattern in range(3):
            offered, chosen = tree_offers, chosen_tree
            for j in range(lobes):
                if pattern == 0:
                    local = 0
                elif pattern == 1:
                    local = lobe_mask
                else:
                    local = sum(1 << i for i in range(width)
                                if (i * 11 + j * 7 + tree_offers) % 13 < 7)
                shift = tree_size + j * width
                offered |= local << shift
                if chosen_tree & (1 << (j + 1)):
                    local &= ~unit.stars[-1]
                chosen |= unit.kernel(local) << shift
            check(chosen & ~offered == 0, "unoffered bridge kernel member")
            absorbed = chosen
            for i in bit_indices(chosen):
                u, v = pairs[i]
                check(chosen & (stars[u] | stars[v]) == 1 << i, "bridge matching conflict")
                absorbed |= predecessors[i]
            check(offered & ~absorbed == 0, "missing bridge absorption")
    return dict(degree=d, vertices=graph.order, edges=len(graph.edges), maximum_outdegree=max_out,
                tree_subsets=tree_mask + 1, combined_offers=3 * (tree_mask + 1))


def bipartite_block(d, field):
    """Return shore size and edges labelled by their perfect matching."""
    if field:
        check(d in (6, 7), "the field example uses six or seven directions")
        side = 7 ** 3
        triples = []
        for a in range(7):
            for b in range(7):
                for c in range(7):
                    u = 49 * a + 7 * b + c
                    for r in range(d):
                        x = (a + r) % 7
                        v = 49 * x + 7 * ((a * x - b) % 7) + (a * x * x - c) % 7
                        triples.append((u, side + v, r))
    else:
        side = d
        triples = [(u, side + v, (v - u) % d) for u in range(d) for v in range(d)]
    graph = Graph(2 * side, [(u, v) for u, v, _ in triples])
    directions = [set() for _ in range(2 * side)]
    for u, v, r in triples:
        directions[u].add(r)
        directions[v].add(r)
    check(graph.connected() and all(row == set(range(d)) for row in directions),
          "block is disconnected or lacks its factorization")
    check((0, side, 0) in triples, "designated edge missing from factor zero")
    rest = [(u, v) for u, v in graph.edges if (u, v) != (0, side)]
    subdivided = Graph(2 * side + 1, rest + [(0, 2 * side), (side, 2 * side)])
    girth = subdivided.girth()
    check(subdivided.connected() and girth == graph.girth() == (8 if field else 4),
          "incorrect block girth")
    return side, triples, girth


def block_coloring(d, centers, field=False):
    """Build a complete total coloring for one even lobe or an odd tree of lobes."""
    side, internal, girth = bipartite_block(d, field)
    m = d // 2
    check((d % 2 == 0 and centers == 0) or
          (d % 2 == 1 and centers >= 2 and centers % 2 == 0), "invalid center path")
    neutral = list(range(3, d + 2))
    old = [v % 2 for v in range(centers)]
    pins = old[:]
    triples = [(v - 1, v, 2 if v % 2 else neutral[0]) for v in range(1, centers)]
    attachments = []
    if centers:
        for v in range(centers):
            colors = neutral if v in (0, centers - 1) else neutral[1:]
            attachments.extend((v, c) for c in colors)
    else:
        attachments.append((None, None))
    local_bounds = []
    for center, bridge in attachments:
        z = len(pins)
        old.append(2)
        pins.append(2)
        if center is not None:
            triples.append((center, z, bridge))
        free = iter(c for c in neutral if c != bridge)
        first_internal = len(triples)
        for j in range(m):
            if j == 0:
                left, right = 1, next(free)
            elif j == 1:
                left, right = next(free), 0
            else:
                right, left = next(free), next(free)
            names = [left if j == 1 else right]
            if j >= 2:
                names.append(left)
            reserved = set(names)
            names.extend(c for c in [2] + neutral if c not in reserved)
            check(len(names) == len(set(names)) == d, "incorrect factor palette")
            start = len(pins)
            old.extend([0] * side + [1] * side)
            pins.extend(old[start:])
            if j >= 2:
                pins[start] = right
            triples.extend([(z, start, left), (z, start + side, right)])
            for u, v, direction in internal:
                if (u, v) == (0, side):
                    continue
                color = 0 if j >= 2 and u == 0 and direction == 1 else names[direction]
                triples.append((start + u, start + v, color))
        lobe = triples[first_internal:]
        # In each of the two shore colors every eligible edge meets z.
        for u, v, _ in lobe:
            if z not in (u, v):
                check({old[u], old[v]} == {0, 1}, "edge bypasses a shore")
        half = (len(pins) - z - 1) // 2
        local_bounds.append(len(lobe) - (d * half + 2))
    graph = Graph(len(pins), [(u, v) for u, v, _ in triples])
    by_edge = {(min(u, v), max(u, v)): c for u, v, c in triples}
    check(graph.connected() and all(len(row) == d for row in graph.adj), "irregular assembly")
    check(all(old[u] != old[v] for u, v in graph.edges), "initial coloring conflict")
    check_coloring(graph, pins, [by_edge[e] for e in graph.edges], d + 2)
    edits = sum(a != b for a, b in zip(old, pins))
    lobes = len(attachments)
    check(lobes == ((d - 2) * centers + 2 if centers else 1), "incorrect lobe count")
    check(local_bounds == [m - 2] * lobes and sum(local_bounds) == edits, "distance gap")
    return dict(degree=d, centers=centers, vertices=graph.order, edges=len(graph.edges),
                lobes=lobes, block_shore_size=side, girth=girth, total_palette=d + 2,
                capacity_deficit_per_lobe=m - 2, exact_distance=edits)


def three_center_graph(d):
    m = d // 2
    start = m - m // 2
    middle = list(range(start, start + m))
    intervals = [list(range(m)), middle, list(range(m, d))]
    deleted = {(i, i) for i in range(d)}
    deleted.update((u, middle[(j + 1) % m]) for j, u in enumerate(middle))
    cross = [(u, d + v) for u in range(d) for v in range(d) if (u, v) not in deleted]
    spokes = [(u + shift, 2 * d + j) for j, interval in enumerate(intervals)
              for u in interval for shift in (0, d)]
    graph = Graph(2 * d + 3, cross + spokes)
    check(all(len(row) == d for row in graph.adj) and Graph(2 * d, cross).connected(),
          "incorrect three-center core")
    for z in (2 * d, 2 * d + 1):
        common = set(graph.adj[z]).intersection(graph.adj[z + 1])
        check(any(u in common and v in common for u, v in cross), "missing forcing triangle pair")
    check(all(any(w >= 2 * d for w in row) for row in graph.adj[:2 * d]), "unforced shore")
    return graph


# A certificate gives the changed vertex names and one base-36 digit per edge.
# Edges are ordered by (smaller endpoint, larger endpoint). The shores start
# at 0 and d, followed by the three centers. Newlines have no significance.
THREE_CENTER_WITNESSES = {
    12: (
        {1: 10},
        "824D76A9C5319025CD74638B63C2B54AD879C6B2A8594D3759362C7ADB484B8572D39A6C"
        "746B3928AC15B5784AC2693DADCB39572648DC5394768B2A27AD863BC459824A6DB935C1"
        "0AD79CA8504D3B6B70"
    ),
    14: (
        {1: 6, 2: 4},
        "F237BDCA459E61F02CA4E58D37B9B082EC7D9F6A35C5482E673AB9FDD6C5238A9EB4F739"
        "BD52EF84C7A64D59372E6AF8CB6C9F453278DE1AEB76F9582C3AD4743EBCADF269858EA7"
        "D654BF2C399AEBD87FC64523278A6F943CB5DE52FC968ABD37410864EA34BF0B9657ECD8"
        "0"
    ),
    16: (
        {1: 11, 2: 17, 3: 14},
        "42ABCFHGED986571302G78C46HAED95F50D2637E84CB9FAG4H702G8D963FCAB5G9A52B3D"
        "F6C8HE476AEHF294B537CGD8HFC64A258GD3E97BA658EF923H7BD4CG98FE735D24GABC1H"
        "BDHFC4EG72A58693DG6B8945C72H3FEAC539B7FAGEH2486DFC943GD68BA7E2H5734GDEB9"
        "HAC8562F2ED7H5CA6F9B4G38E2BC68A35HGD9F710B839AHD6HE40B3C57FE64G0"
    ),
    18: (
        {1: 13, 2: 18, 3: 12, 4: 15},
        "B2F85CAGHI74J39ED1802E7AJ5F6CH3BIG94C0D284375AEB6GJFH948902FGJ6H5EIDB7A3"
        "IEB0H26A9D3758C4JGAI79F2HEJD8GC4365BDF3C9B2J4HA8IG6E75ECJ76DH23G9B458IFA"
        "FAC3DJG924I7E6B58HB46HJC3E82GD57AF1IJG8IC4D5672F9AHBE3695E73IHB4G2JFC8DA"
        "G6HBI978F3EA2D54CJ57F8AJ4EDBICH2936G7DEA56BI98CFJH32G43HDJ4F5BCG896EAI27"
        "25G4BA8D3I7JF96ECH92IG3E6F4C5BDA7HJ10JA6HIGE9C7DI0BF986354CF8D0"
    ),
    20: (
        {1: 15, 2: 7, 3: 5, 4: 16, 5: 18},
        "52B4F68DCL7H9JKGIA319028K3A4IJ6GBD75HECLC0D284GIA359HBFL6KEJ7E302JL94KH6"
        "CIGF8BADL740J2FCDA3EIH56K9B8A486E203FGKD9LJCH5B75DC8AI279ELF4BH3J6KG3ABH"
        "G7C25DJK8I9E6LF4HB7GCD932J5L68KAIF4E83JK59E672BAGD4LFICHDFE3J5HIBK267AC4"
        "LG19BL67IEKHA9G2FC8D345JJ9DELC54KGB823AF7H6IGIF5H38K6JCLA2EB479D6KLFBGJ5"
        "HIC47E29D8A3F8KC7LDEHB69345I2GJAEHIAKGFB3584CJL972D6I6GL94B7F8HADEKJ352C"
        "2JH9D6AC8FEI7G34B5KLK294FHL5GE7BI8A6DJC10G5I3AB7I9DEJ6L04FK8F35CEH7G80"
    ),
    22: (
        {1: 5, 2: 15, 3: 13, 4: 11, 5: 8, 6: 22},
        "B27GLEA8K5C3M9DFNHIJ61J02EA7LDF3GC6NH8KM4BI9N0829MDIAL45HB3KC76GJELIE024"
        "8FM76HBCKNG539AJ3AC0827H4IDFK65GM9JELNKF6EJ02CDA9IL7G45NHMB3I6LBH02E9KJN"
        "A8D4G53F7C5CBDFG62JE48K9HL3A7NMI8L94NCFG2HKI5EJ36MD7BAA9F3DBKHE2NCGJ6I47"
        "8M5LB78KLNJEA92G36MHID5CF4984N53DF6BE2JMC7AGLH1KCNGLMIHJ456327BFK9ADE8MJ"
        "KA74GIN3C8D25ELBF9H6GKM9ADC3578IEF2JBLN46HD35MBKL69H4A7J82FCIEGN65AFKE4B"
        "LM7G9IC82NH3JDH4N5IJA936DML7FBE82CKG4H7C6M3BKGFJ9AENID825LEMJH97I5GNBF83"
        "L4A6DK2C2GDI3F5CMJNB64HAL9EK87F23G859MJIHNAD4L7BCE610DI64H8BKNL7C8GK05MB"
        "5EDMFI93AJF40"
    ),
    24: (
        {1: 20, 2: 13, 3: 15, 4: 14, 5: 23, 6: 12, 7: 17},
        "J2E67BNLIGPMFC8O4HD3K951E029HLBP6C83DI457MNGFAOJ40H2MNOKB53PG9A6JLCF8I7E"
        "ONK02IGJ54L9MDPB6E87CHA38640B29HFOCIN5LKAD3PJ7GM7PABD02CJ94LKMGF8I56HE3O"
        "39N5F024E7HI8MLDJKAOBPG6KE6NOP3209A74CMG8FLIJB5DD4ECH8OL25KAP63B79JMGIFN"
        "93P7JFEAM2CB6O45KHNG8DILGFIMLOPK8A26HEC39J4D5NB7BA3689J4DLI27FHM5GEPNCKO"
        "H87LG3M56NKO2BPEFID9CJ1ALK9DNC4E37AI52JHOP86MFBGCI54MLF8NO3BDJ29GAH7KEP6"
        "F5MP7AKJGE8D6L32CBINOH94JOGF3I9D7PNHE5AK2LB46MC8AMD9EJ6F8BKNCGI732OLP45H"
        "NHJI4GC35KMEBPF98O72AD6L6B8AI57FOCDMGHL3EPNK249JPDLOCKHIAGJN43E59F6MB287"
        "MGH3K4DPB96F8EJ7NCAO5L2I2CFJ5DG793LAO8BHIN46MEKP52BKAE6CIMHJ7ONDGLP493F1"
        "0LC8PNA8HM4EDH7F6G0F49KOJNADIKBEC530"
    ),
    26: (
        {1: 19, 2: 13, 3: 15, 4: 14, 5: 25, 6: 8, 7: 21, 8: 17},
        "72HAQFN98K6G5OBCEIJL34RPD1802RBKPEMDHQLF5NOA736CI4G950O2CJ76BPAKF8NHMEQR"
        "IL9G34CGK02BAREILN8PHD4936M7OQJ5PIR0J29QDN4CM68LK5BAOG3HF79MEFK02LC8N4B3"
        "AJ67GHRQD5OILPJ7503246DRAIKQHONCF9EMBGA4OQM8G20P76HRE93KB5DJCNFI6F9GDMI0"
        "2357LQBC8PJ4KAERNOIQFMHDO5P269CJ8RLA4EBNK73GJO3A9G7LIF2DRP5BK6EQH4N8MCEK"
        "H4O58G7Q32NC9J6IFLMBDARPKN498ARJH3752FOLMCGBEPI6QDH8QIPNAFM9ROE27G4D5CJK"
        "6L1B3HMJGIC6DOAB9N2QFEKPR8L547GBP67OEQ4RC9D3A2J8MNI5FKLHQDNCFKLB8G5JPH9I"
        "2R7A6M34EO73A5QLMRBHOC8ID462PGNFJE9KDEG8BPNIA7MRL4J9F32H5COQK6MRLEIH5NK4"
        "F3JQ6GDBO2P79C8A4LI3EF6MKPJ8BOGDR5C972QAHNRA8N6E943JQIFG7LKPH5DO2BMCF95L"
        "47QDCNHEORB3AIGM8K62PJB6CP34HEFIL7JQKGM8NO9DAR252C6BL3DKG5FMAPEOI7Q4NJ8H"
        "9RN2DKJR3O569GICME4APHQ8FL710JBDC6P8HOJLAEBKQHM0E547M3PNFRDFLI93G80"
    ),
    28: (
        {1: 4, 2: 18, 3: 15, 4: 17, 5: 7, 6: 21, 7: 14, 8: 26, 9: 10},
        "82P57FHEC4ABJIO3DSKRGTN69LQ1K02JNLIHSQ8EBO9DGFT36CA57RMPO0A2DBS986KJRMGQ"
        "TLNHEFCP4573EHC02AQ5M793NP6GKI4BSJTR8OLD9N40C2R8356LITDOMAF7BPQEKSJGBTAG"
        "Q02NDJP8MFESH35CI4KLR96ONMEFS0G2BHORD976PK3TAI5CJ48QSAJT38I20HQGBKN4RMPL"
        "6FDOC5978RI5D4T02MHESJC96ONPAL7G3KFB6PMRHI94027FGSKQOC8JL3BDEN5T5BHO8FCN"
        "6Q24API7M9J3SGKLDTREFKPJ6LN87OC2E3R5HDG9BISQT4MAP4QIGJMABRT32LF69EON7D85"
        "HSKCAOTSMBRCL7DQP2EFGH95K84N63IJQ5FB7R89CHKG632JDALTE4OMIP1SHI38457LFTER"
        "GS62NQDK9JACMOPB4QDLFP3EGAOS9KRT265CM7HB8INJGE8MCSHPQIBNO9D5724F3RJTKA6L"
        "J36QAEK7PGRCTOL4BI2M5S9FNH8D7DLHITPFK9NJSC4QME82ROG6AB35MFOKP3SDLI5N8CBT"
        "A7J429QHGER6I9G7KA453JSBDLNC8OER6H2MPQFT3JN9R6GTI5F4K7QMHLCPA8E2SBDOCGS3"
        "TOEKM6874A5I9BPLFQDN2JRHDCRELGQ34PMTAH8F5NJBS7O6I29KLSKC9Q6OJE3FM5H8ARBG"
        "IDNPT7242756N9DBAKLIFPJR48TSMOQH3EGCR29NEMODT4GLI6KAJC57QH8BF3P10L74BHJ6"
        "MSONFA9EDC5TQ07HNLPS34QI8KERGMIAF0"
    ),
}


def optimal_three():
    results = []
    for d in range(12, 29, 2):
        graph = three_center_graph(d)
        m = d // 2
        old = [0] * d + [1] * d + [2] * 3
        check(all(old[u] != old[v] for u, v in graph.edges), "incorrect optimal partition")
        changes, digits = THREE_CENTER_WITNESSES[d]
        pins = old[:]
        for v, c in changes.items():
            pins[v] = c
        check_coloring(graph, pins, [int(letter, 36) for letter in digits], d + 2)
        # Colors 0 and 1 meet a center, color 2 avoids all centers.
        for u, v in graph.edges:
            check(v >= 2 * d or {old[u], old[v]} == {0, 1}, "invalid shore cover")
        capacities = [3, 3, d] + [graph.order // 2] * (d - 1)
        deficit = len(graph.edges) - sum(capacities)
        edits = sum(a != b for a, b in zip(old, pins))
        check(deficit == edits == m - 5, "three-center distance gap")
        results.append(dict(degree=d, vertices=graph.order, edges=len(graph.edges),
                            pinned_capacity=sum(capacities), exact_distance=edits))
    return results


def center_groups(k):
    sizes = [3] * (k - 2)
    if sum(sizes) % 2 == 0:
        sizes[-1] += 1
    h = sum(sizes)
    d = 12 * (h + 1)
    length = (d - h - 1) // 2
    intervals = [[(j * (d // 3) + i) % d for i in range(length)] for j in range(3)]
    centers = []
    groups = []
    deleted, spokes, between = set(), [], []
    for j, size in enumerate(sizes):
        group = []
        for kind in [0, 1, 2, 1][:size]:
            x = len(centers)
            z = 2 * d + x
            interval = intervals[kind]
            centers.append((j, kind))
            group.append(z)
            for pos, u in enumerate(interval):
                v = interval[(pos + x) % length]
                check((u, v) not in deleted, "overlapping deleted matchings")
                deleted.add((u, v))
                spokes.extend([(u, z), (d + v, z)])
        groups.append(group)
    for x, (j, _) in enumerate(centers):
        between.extend((2 * d + y, 2 * d + x) for y in range(x) if centers[y][0] != j)
    cross = [(u, d + v) for u in range(d) for v in range(d) if (u, v) not in deleted]
    graph = Graph(2 * d + h, cross + spokes + between)
    adj = [set(row) for row in graph.adj]
    check(graph.connected() and Graph(2 * d, cross).connected(), "disconnected core")
    old = [0] * d + [1] * d + [j + 2 for j, _ in centers]
    check(all(old[u] != old[v] for u, v in graph.edges), "improper k-color assignment")
    for j, group in enumerate(groups):
        check(all(adj[u].intersection(group) for u in range(2 * d)), "unforced shore vertex")
        pairs = [(0, 1), (1, 2)]
        if len(group) == 4:
            pairs.append((1, 3))
        for first, second in pairs:
            witnesses = [other[first] for i, other in enumerate(groups) if i != j]
            compare = [group[first], group[second]]
            common = set.intersection(*(adj[x] for x in compare + witnesses))
            pair = next((e for e in cross if e[0] in common and e[1] in common), None)
            check(pair is not None, "missing common shore edge")
            clique = witnesses + list(pair)
            check(all(v in adj[u] for u, v in combinations(clique, 2)), "forcing clique missing")
            check(all(v in adj[u] for u in compare for v in clique), "unforced center pair")
    loss = sum(d - len(row) for row in graph.adj)
    check(max(map(len, graph.adj)) == d and loss == sum(b * (b + 1) for b in sizes),
          "incorrect degree deficit")
    overfull = len(graph.edges) - d * (graph.order // 2)
    lower = overfull - 2 * h
    check(2 * overfull == d - loss and 2 * lower >= d - 9 * h > 0, "edit lower bound")
    return dict(chromatic_number=k, degree=d, vertices=graph.order, edges=len(graph.edges),
                centers=h, degree_deficit=loss, edit_lower_bound=lower)


def main():
    schedules, kernels = small_schedules()
    blocks = [block_coloring(d, 0) for d in (4, 6, 8, 12)]
    blocks.extend([block_coloring(6, 0, True), block_coloring(7, 2, True),
                   block_coloring(7, 4), block_coloring(9, 4)])
    summary = dict(verified=True, small_absence_examples=schedules, exhaustive_kernels=kernels,
                   smaller_family_checks=smaller_family_checks(), multiple_absence_examples=multiple_absences(),
                   bridge_kernel_checks=bridge_kernels(),
                   block_colorings=blocks, three_center_distances=optimal_three(),
                   uniquely_colorable_examples=[center_groups(k) for k in (3, 4, 5, 6)])
    payload = (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("ascii")
    output = Path(__file__).resolve().with_name("summary.json")
    with TemporaryDirectory(dir=str(output.parent)) as directory:
        candidate = Path(directory) / output.name
        candidate.write_bytes(payload)
        candidate.replace(output)
    print("Verified all finite certificates. Wrote summary.json.")


if __name__ == "__main__":
    main()
