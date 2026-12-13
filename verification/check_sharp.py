"""Construct and check selected total colorings from Theorem 6.

Standard library only. The proof in the article is independent of these tests.
Run with assertions enabled. The input graphs, including the cyclic deletions,
are built here without using any of the archived strings of edge colors.
"""
from collections import defaultdict, deque


def edge(i, j):
    assert i != j
    return (min(i, j), max(i, j))


def factor(adj, left, right, need):
    """Select edges realizing demands on both shores by augmenting paths."""
    assert sum(need[x] for x in left) == sum(need[x] for x in right)
    chosen = {v: set() for v in left | right}
    neighbors = {v: sorted(adj[v] & right) for v in left}
    for start in sorted(left):
        while len(chosen[start]) < need[start]:
            pred = {start: None}
            queue = deque([start])
            end = None
            while queue and end is None:
                u = queue.popleft()
                if u in left:
                    near = (v for v in neighbors[u] if v not in chosen[u])
                else:
                    near = sorted(chosen[u])
                for v in near:
                    if v in pred:
                        continue
                    pred[v] = u
                    if v in right and len(chosen[v]) < need[v]:
                        end = v
                        break
                    queue.append(v)
            assert end is not None
            while end != start:
                u = pred[end]
                chosen[u].symmetric_difference_update([end])
                chosen[end].symmetric_difference_update([u])
                end = u
    assert all(len(chosen[v]) == need[v] for v in left | right)
    return {edge(u, v) for u in left for v in chosen[u]}


def adjacencies(edges):
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def bisect_incidence(pairs):
    """Pair incident edges in an Eulerian bipartite graph and alternate."""
    graph = adjacencies(pairs)
    marked = set()
    for start in sorted(graph):
        while graph[start]:
            u, parity = start, 0
            while graph[u]:
                v = min(graph[u])
                graph[u].remove(v)
                graph[v].remove(u)
                if not parity:
                    marked.add(edge(u, v))
                parity ^= 1
                u = v
            assert u == start and parity == 0
    return marked


def example(d, groups=0):
    """Zero groups denotes F_d. Otherwise groups is the number p in Section 7."""
    regular = groups == 0
    if regular:
        assert d % 2 == 0 and d >= 12
        sizes, loss, s = [3], 0, d // 2
    else:
        sizes = [3] * groups
        sizes[-1] += (groups % 2 == 0)
        loss = sum(h * (h + 1) for h in sizes)
        s = (d - sum(sizes) - 1) // 2
        assert d % 6 == 0 and d >= 14 * (sum(sizes) + 1)
    p, H = len(sizes), sum(sizes)
    A, B = set(range(d)), set(range(d, 2*d))
    C = list(range(2*d, 2*d + H))
    w = 2*d + H
    g = {x: i for x, i in zip(C, (i for i, h in enumerate(sizes) for _ in range(h)))}
    old = [0]*d + [1]*d + [g[x] + 2 for x in C]
    G = {edge(i, j) for i in A for j in B}
    inner = {edge(i, j) for i in C for j in C if i < j and g[i] != g[j]}
    G.update(inner)
    for x in C:
        if regular:
            start = [0, s-s//2, s][x-2*d]
            shift = int(x == C[1])
        else:
            kind = [0, 1, 2, 1][x-2*d-sum(sizes[:g[x]])]
            start, shift = kind * (d//3), x-2*d
        for i in range(s):
            u, v = (start+i) % d, d + (start + (i+shift) % s) % d
            G.remove(edge(u, v))
            G.update([edge(x, u), edge(x, v)])
    assert 2*len(G) == d*w-loss and all(old[u] != old[v] for u, v in G)
    adj = adjacencies(G)
    M = (d-loss)//2 - 2*H + sum(h//2 for h in sizes)
    if regular:
        outer = sorted(A - set(range(s-s//2, 2*s-s//2)))
        T = {edge(outer[i], d+outer[(i+1) % s]) for i in range(M)}
    else:
        T = set(sorted(factor(adj, A, B, [1]*w))[:M])
    assert len(T) == M and T <= G
    cols = {e: 0 for e in T}
    marks = set(v for e in T for v in e)
    for x in C:
        for shore, color in [(A, 1), (B, 0)]:
            v = min((adj[x] & shore)-marks)
            marks.add(v)
            cols[edge(x, v)] = color
    a = M+H
    rem = (G-set(cols)) | {edge(w, v) for v in marks}
    aux = {edge(w, v) for v in marks}

    def round_edges(color, taken):
        assert taken <= rem
        busy = {v for e in taken for v in e}
        assert len(busy) == 2*len(taken)
        match = taken | factor(adjacencies(rem), A-busy, B-busy, [1]*(w+1))
        rem.difference_update(match)
        for e in match:
            cols[e] = color

    if regular:
        round_edges(2, set())
        adj = adjacencies(rem)
        round_edges(3, {edge(C[0], min(adj[C[0]] & B)),
                        edge(C[2], min(adj[C[2]] & A))})
        E0, E2 = edge(w, C[0]), edge(w, C[2])
        rem.update([E0, E2])
        aux.update([E0, E2])
        side = {C[0], C[2]}
        b, color = s-1, 4
    else:
        R = d-2*a
        rounds = list(range(2, R+2))
        idle = {r: {x for x in C if g[x]+2 == r} for r in rounds}
        extra = None
        if 4 in sizes:
            extra = C[0]
            idle[p+1].add(extra)
        single = [x for x in C for _ in range(sizes[g[x]]+2-int(x == extra))]
        assert len(single) == R-p
        for r, x in zip(rounds[p:], single):
            idle[r].add(x)
        used = {r: set(idle[r]) for r in rounds}
        plan = {r: set() for r in rounds}
        for e in sorted(inner):
            r = next(i for i in rounds[p:] if used[i].isdisjoint(e))
            plan[r].add(e)
            used[r].update(e)
        pairs = {(x, w+r) for r in rounds for x in C if x not in used[r]}
        take_A = bisect_incidence(pairs)
        for r in rounds:
            adj = adjacencies(rem)
            for x in C:
                if x not in used[r]:
                    shore = A if (x, w+r) in take_A else B
                    v = min((adj[x] & shore)-used[r])
                    plan[r].add(edge(x, v))
                    used[r].add(v)
            round_edges(r, plan[r])
        side = set(C[:(H+1)//2])
        b, color = a, R+2

    # Complete the two prescribed parts. Both are then factored directly.
    other = (set(C) | {w}) - side
    left, right = A | side, B | other
    cross = {(u, v) for u, v in rem if u in A and v in B}
    first = {e for e in rem-cross if len(left.intersection(e)) == 1}
    if regular:
        first.remove(E2)
    adj = adjacencies(first)
    assert all(len(adj[x]) == b for x in C+[w])
    need = [b-len(adj[x]) for x in range(w+1)]
    first.update(factor(adjacencies(cross), A, B, need))
    for part, L, U in [(first, left, right), (rem-first, A | other, B | side)]:
        ad = adjacencies(part)
        assert all(len(ad[x]) == b for x in L | U)
        for _ in range(b):
            for u, v in factor(ad, L, U, [1]*(w+1)):
                ad[u].remove(v)
                ad[v].remove(u)
                cols[u, v] = color
            color += 1
    assert color == d+2
    new = old.copy()
    for u, v in T:
        new[u] = cols[edge(u, w)]
    for e in aux:
        del cols[e]

    # Check the total coloring on the initial graph, independently of the split.
    assert set(cols) == G
    assert all(0 <= c < d+2 for c in new + list(cols.values()))
    seen = [{c} for c in new]
    for (u, v), c in cols.items():
        assert new[u] != new[v] and c not in seen[u] and c not in seen[v]
        seen[u].add(c)
        seen[v].add(c)
    edits = sum(x != y for x, y in zip(old, new))
    capacities = 2*H + (d-p)*(w//2) + sum((w-h)//2 for h in sizes)
    assert edits == M == len(G)-capacities
    return d, p, len(G), edits


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    for degree in range(12, 42, 2):
        print('regular', *example(degree))
    for p in range(1, 7):
        H = 3*p + int(p % 2 == 0)
        d = 6*((14*(H+1)+5)//6)
        print('grouped', *example(d, p))

