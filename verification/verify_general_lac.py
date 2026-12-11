#!/usr/bin/env python3
"""Finite rotation classes, linear-forest partitions, and rational certificates.

Run with Python 3.8 or later. The small census uses every labeled simple
regular graph of positive degree through order five and one graph from each
isomorphism class at order six. All reported counts are measured at run time.
"""
from collections import Counter, deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import log, log2
from random import Random


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def size(mask):
    return bin(mask).count("1")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def edge(a, b):
    return (a, b) if a < b else (b, a)


def mask_of(vertices):
    mask = 0
    for v in vertices:
        mask |= 1 << v
    return mask


def cl_edges(vertices):
    return {edge(a, b) for a, b in combinations(vertices, 2)}


def path_edges(path):
    return {edge(a, b) for a, b in zip(path, path[1:])}


class Forest:
    def __init__(self, g, state):
        self.adj = [0] * g.n
        for i in bits(state):
            a, b = g.edges[i]
            self.adj[a] |= 1 << b
            self.adj[b] |= 1 << a
        self.ends = tuple(2 - size(row) for row in self.adj)
        check(min(self.ends, default=0) >= 0, "forest degree exceeds two")
        self.paths = []
        self.comp = [-1] * g.n
        self.pos = [-1] * g.n
        for start, count in enumerate(self.ends):
            if not count or self.comp[start] >= 0:
                continue
            path, last, v = [], -1, start
            while True:
                self.pos[v] = len(path)
                self.comp[v] = len(self.paths)
                path.append(v)
                row = self.adj[v] & ~(1 << last) if last >= 0 else self.adj[v]
                if not row:
                    break
                last, v = v, (row & -row).bit_length() - 1
            self.paths.append(path)
        check(-1 not in self.comp, "forest contains a cycle")

    def targets(self, x, w):
        check(self.ends[x] > 0, "rotation source is internal")
        if self.comp[x] != self.comp[w]:
            check(self.ends[w] == 0, "two distinct paths could be joined")
            return tuple(bits(self.adj[w]))
        step = -1 if self.pos[x] < self.pos[w] else 1
        return (self.paths[self.comp[w]][self.pos[w] + step],)

    def predecessor(self, x, w):
        if self.comp[x] == self.comp[w]:
            return self.targets(x, w)[0]
        check(self.ends[w] == 0, "different-path pivot is an endpoint")
        return self.paths[self.comp[w]][self.pos[w] - 1]


class Graph:
    def __init__(self, n, edges):
        self.n = n
        self.edges = tuple(sorted(set(edge(a, b) for a, b in edges)))
        self.index = {e: 1 << i for i, e in enumerate(self.edges)}
        self.adj = [0] * n
        for a, b in self.edges:
            check(0 <= a < b < n, "invalid simple edge")
            self.adj[a] |= 1 << b
            self.adj[b] |= 1 << a
        self.degree = [size(row) for row in self.adj]
        self.full = (1 << n) - 1
        self._views = {}
        self._match = {0: 0}

    def view(self, state):
        if state not in self._views:
            self._views[state] = Forest(self, state)
        return self._views[state]

    def encode(self, edges):
        state = 0
        for a, b in edges:
            state |= self.index[edge(a, b)]
        return state

    def rotation(self, state, x, w, z):
        return state ^ self.index[edge(x, w)] ^ self.index[edge(w, z)]

    def neighbors(self, vertices):
        result = 0
        for v in bits(vertices):
            result |= self.adj[v]
        return result

    def ball(self, start, radius):
        result = 1 << start
        for _ in range(radius):
            result |= self.neighbors(result)
        return result

    def matching_size(self, mask):
        if mask not in self._match:
            bit = mask & -mask
            u = bit.bit_length() - 1
            rest = mask ^ bit
            best = self.matching_size(rest)
            for v in bits(self.adj[u] & rest):
                best = max(best, 1 + self.matching_size(rest ^ (1 << v)))
            self._match[mask] = best
        return self._match[mask]

    def components(self):
        left = self.full
        while left:
            part = left & -left
            while True:
                grown = part | self.neighbors(part)
                if grown == part:
                    break
                part = grown
            yield tuple(bits(part))
            left &= ~part

    def induced(self, vertices):
        label = {v: i for i, v in enumerate(vertices)}
        return Graph(len(vertices), [(label[a], label[b]) for a, b in self.edges
                                     if a in label and b in label])

    def hamilton_paths(self):
        def extend(start, last, seen, state):
            if seen == self.full:
                if start <= last:
                    yield state
                return
            for w in bits(self.adj[last] & ~seen):
                yield from extend(start, w, seen | (1 << w), state | self.index[edge(last, w)])
        for v in range(self.n):
            yield from extend(v, v, 1 << v, 0)


def exact_start(g):
    if g.n == 0:
        return 0
    # A Hamilton path attains the elementary lower bound of one component.
    state = next(g.hamilton_paths(), None)
    if state is not None:
        return state
    # Complete search in decreasing edge cardinality for other small components.
    for k in range(g.n - 2, -1, -1):
        for subset in combinations(g.edges, k):
            state = g.encode(subset)
            if linear(g.n, subset):
                return state
    raise RuntimeError("missing empty forest")


def linear(n, edges):
    parent, degree = list(range(n)), [0] * n

    def root(a):
        while a != parent[a]:
            a = parent[a]
        return a
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
        x, y = root(a), root(b)
        if max(degree[a], degree[b]) > 2 or x == y:
            return False
        parent[x] = y
    return True


def fixed_vectors(ends):
    for counts in product(*(range(x + 1) for x in ends)):
        if counts != ends:
            yield counts


stats = Counter()
worst_internal = None


def rotation_class(g, initial, fixed, audit=False):
    global worst_internal
    queue, members, witness = deque([initial]), {initial}, {}
    free_sets = {}
    while queue:
        state = queue.popleft()
        f = g.view(state)
        check(all(t <= e for t, e in zip(fixed, f.ends)), "fixed occurrence lost")
        free = mask_of(v for v, e in enumerate(f.ends) if e > fixed[v])
        free_sets[state] = free
        for x in bits(free):
            witness.setdefault(x, state)
            for w in bits(g.adj[x]):
                for z in f.targets(x, w):
                    if z == x:
                        continue
                    new = g.rotation(state, x, w, z)
                    if new not in members:
                        members.add(new)
                        queue.append(new)
    c = mask_of(witness)
    boundary = g.neighbors(c) & ~c
    f0 = g.view(initial)
    b1 = mask_of(w for w in bits(boundary) if size(f0.adj[w] & c) == 1)
    if audit:
        r = g.degree[0]
        k = sum(f0.ends) - sum(fixed)
        check(k > 0 and 4 * size(c) >= (r + 2) * k, "path-count bound")
        internal = sum(size(g.adj[v] & c) for v in bits(c)) // 2
        bc = max((size(g.adj[w] & c) for w in bits(b1)), default=0)
        tmax = max(size(g.adj[v] & c) for v in bits(c))
        if 2 * bc <= r and r:
            ratio = Q(tmax, r)
            if worst_internal is None or ratio < worst_internal:
                worst_internal = ratio
        if 2 * bc <= r and 2 * tmax <= r:
            stats["internal_at_most_half"] += 1
        check(2 * bc > r or 4 * tmax > r + 2, "sharpened dichotomy")
        base_fedges = sum(size(f0.adj[v] & c) for v in bits(c))
        matching = g.matching_size(c)
        check(2 * matching <= base_fedges, "internal matching theorem")
        check(internal <= (tmax + 1) * matching, "edge coloring / matching density")
        check(2 * bc > r or tmax >= r // 2, "half-degree alternative")
        for state, free in free_sets.items():
            f = g.view(state)
            cover = mask_of(v for v in bits(c) if f.adj[v] & c)
            uncovered = c & ~cover
            check(g.neighbors(uncovered) & uncovered == 0, "vertex-cover theorem")
            check(g.neighbors(free) & c & ~cover == 0, "internal-neighbor incidence")
            check(2 * bc > r or any(4 * size(g.adj[v] & c) > r + 2
                                     for v in bits(cover)), "dichotomy on the cover")
            check(all(size(f.adj[w] & c) == size(f0.adj[w] & c) > 0
                      for w in bits(boundary)), "boundary type changed")
            fdeg = sum(size(f.adj[v] & c) for v in bits(c))
            check(fdeg == base_fedges, "internal forest-edge count changed")
            check(2 * internal <= (2 * tmax - 1) * fdeg, "weighted edge bound")
            delta = sum(f.ends[v] for v in bits(c))
            left = sum(size(g.adj[w] & c) for w in bits(b1)) + 2 * internal
            check(2 * left >= r * (size(b1) + fdeg + delta), "cut inequality")
            for x in bits(free):
                targets = set()
                for w in bits(g.adj[x]):
                    z = f.predecessor(x, w)
                    targets.add(z)
                    if z != x:
                        new = g.rotation(state, x, w, z)
                        nf = g.view(new)
                        check(new in members and x in nf.targets(z, w), "inverse rotation")
                        check(nf.ends[x] + 1 == f.ends[x] and nf.ends[z] == f.ends[z] + 1,
                              "rotation occurrence balance")
                check(len(targets) == r, "one-step injection")
        stats["classes"] += 1
        stats["representatives"] += len(members)
    return c, b1, witness, members


def audit_all(g, starts):
    # Each class can be entered from many (forest, fixed multiset) pairs.
    visited = {}
    for initial in starts:
        for fixed in fixed_vectors(g.view(initial).ends):
            known = visited.setdefault(fixed, set())
            if initial not in known:
                _, _, _, members = rotation_class(g, initial, fixed, True)
                known.update(members)


def cycle(n):
    return Graph(n, [edge(i, (i + 1) % n) for i in range(n)])


def hub(block_template, count, singleton=False):
    # Cubic lobes are subdivided K4's. Quartic lobes are K5 minus one edge.
    if block_template == "cubic":
        local = (cl_edges(range(4)) - {(0, 1)}) | {(0, 4), (1, 4)}
        arm, line = [4], [4, 0, 2, 3, 1]
    else:
        local = cl_edges(range(5)) - {(0, 1)}
        arm, line = [0, 1], [0, 2, 3, 4, 1]
    offset = 4 if singleton else 1
    graph = {(0, j) for j in (1, 2, 3)} if singleton else set()
    forest = set()
    for i in range(count):
        b = offset + 5 * i
        center = 1 + i // 2 if singleton else 0
        graph.update((b + a, b + v) for a, v in local)
        graph.update((center, b + a) for a in arm)
        forest.update(path_edges([b + a for a in line]))
        if singleton or i < 2:
            forest.add((center, b + line[0]))
    g = Graph(offset + 5 * count, graph)
    state = g.encode(forest)
    cut = (1, 2, 3) if singleton else (0,)
    remainder = g.induced([v for v in range(g.n) if v not in cut])
    lower = len(list(remainder.components())) - len(cut)
    check(len(g.view(state).paths) == lower, "cut lower bound fails to certify minimum")
    return g, state


def all_hub_starts(g, blocks):
    # Equality in the cut-vertex lower bound gives exactly one spanning
    # path per lobe after deleting the hub, and attachments in two lobes.
    options = []
    for vertices in g.induced(range(1, g.n)).components():
        vertices = tuple(i + 1 for i in vertices)
        local = g.induced(vertices)
        paths = []
        for state in local.hamilton_paths():
            forest = g.encode([edge(vertices[a], vertices[b]) for i in bits(state)
                               for a, b in (local.edges[i],)])
            ends = [vertices[v] for v, count in enumerate(local.view(state).ends)
                    if count and g.adj[0] & (1 << vertices[v])]
            paths.append((forest, ends))
        options.append(paths)
    check(len(options) == blocks, "lobes at the separator")
    for choices in product(*options):
        forest = sum(choice[0] for choice in choices)
        for left, right in combinations(range(blocks), 2):
            for a, b in product(choices[left][1], choices[right][1]):
                yield forest | g.index[(0, a)] | g.index[(0, b)]


def radius_six():
    # A degree-six obstruction with four forced occurrences in the hub's ball.
    edges, forest = set(), set()
    for i in range(3):
        b = 1 + 7 * i
        edges |= (cl_edges(range(b, b + 7)) - {(b, b + 1)}) | {(0, b), (0, b + 1)}
        forest |= path_edges([b] + list(range(b + 2, b + 7)) + [b + 1])
        if i < 2:
            forest.add((0, b))
    g = Graph(22, edges)
    f = g.view(g.encode(forest))
    check(set(g.degree) == {6} and g.ball(0, 2) == g.full, "degree-six obstruction")
    check(len(f.paths) == len(list(g.induced(range(1, 22)).components())) - 1 == 2,
          "degree-six cut witness")


def regular_suite():
    petersen = {edge(i, (i + 1) % 5) for i in range(5)}
    petersen |= {edge(5 + i, 5 + (i + 2) % 5) for i in range(5)}
    petersen |= {(i, i + 5) for i in range(5)}
    near = {(i, 7 + (i + j) % 7) for i in range(7) for j in range(3)}
    near -= {(0, 7), (1, 8)}
    near |= {(0, 1), (7, 8)}
    graphs = [cycle(3), cycle(5), cycle(7), cycle(9), Graph(10, petersen), Graph(14, near)]
    rng = Random(271828)
    for n, r in ((8, 3), (10, 3), (8, 4), (8, 5)):
        for _ in range(2):
            edges = {edge(v, (v + j) % n) for v in range(n) for j in range(1, r // 2 + 1)}
            if r % 2:
                edges |= {edge(v, v + n // 2) for v in range(n // 2)}
            for _swap in range(50):
                (a, b), (c, d) = rng.sample(sorted(edges), 2)
                if len({a, b, c, d}) == 4 and edge(a, d) not in edges and edge(b, c) not in edges:
                    edges = (edges - {(a, b), (c, d)}) | {edge(a, d), edge(b, c)}
            g = Graph(n, edges)
            check(set(g.degree) == {r}, "switch changed regularity")
            graphs.append(g)
    return graphs


def all_small():
    # Enumerate all labelled regular graphs through order five and one member
    # of each labelled orbit through six (canonical keys from permutations).
    from itertools import permutations
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        seen = set()
        for mask in range(1 << len(edges)):
            if mask in seen:
                continue
            sample = [edges[i] for i in bits(mask)]
            degree = [0] * n
            for a, b in sample:
                degree[a] += 1
                degree[b] += 1
            if len(set(degree)) > 1 or degree[0] == 0:
                continue
            g = Graph(n, sample)
            if n == 6:
                edge_id = {e: 1 << i for i, e in enumerate(edges)}
                for p in permutations(range(n)):
                    seen.add(sum(edge_id[edge(p[a], p[b])] for a, b in sample))
            starts = list(g.hamilton_paths())
            if not starts:
                # Enumerate ALL minimum forests, also for disconnected inputs.
                for k in range(n - 2, -1, -1):
                    starts = [g.encode(s) for s in combinations(g.edges, k) if linear(n, s)]
                    if starts:
                        break
            audit_all(g, starts)
            stats["small_graphs"] += 1


class Selector:
    """Fixed original graph power. Recompute polynomial by deletion at every update."""
    def __init__(self, original, tilt=Q(2)):
        self.n = original.n
        self.closed = tuple(original.ball(v, 6) for v in range(self.n))
        self.full = (1 << self.n) - 1
        self.m = max((size(row) for row in self.closed), default=1)
        self.x = tuple(Q(1, 4 * self.m) for _ in range(self.n))
        self.tilt = tilt
        self.steps = 0

    def polynomial(self, x):
        @lru_cache(None)
        def z(mask):
            if not mask:
                return Q(1)
            bit = mask & -mask
            a = bit.bit_length() - 1
            return z(mask ^ bit) - x[a] * z(mask & ~self.closed[a])
        return z

    def select(self, outcomes):
        # Each entry is (positive probability, payload, complete multiplier vector).
        check(sum(row[0] for row in outcomes) == 1, "reference distribution")
        before = self.polynomial(self.x)
        zv = before(self.full)
        check(zv > 0, "nonpositive polynomial at start")
        coeff = [before(self.full & ~nb) for nb in self.closed]
        means = [Q(0)] * self.n
        best = None
        for prob, data, mult in outcomes:
            check(prob > 0 and min(mult, default=1) > 0, "nonpositive outcome")
            changed = mask_of(i for i, val in enumerate(mult) if val != 1)
            check(all((changed & ~self.closed[i]) == 0 for i in bits(changed)), "clique support")
            for i, val in enumerate(mult):
                means[i] += val * prob
            new = tuple(x * m for x, m in zip(self.x, mult))
            value = zv - sum((new[i] - self.x[i]) * coeff[i] for i in bits(changed))
            if best is None or value > best[0]:
                best = (value, data, new)
        check(all(m <= 1 for m in means) and best[0] >= zv, "conditional Shearer step")
        value, data, self.x = best
        after = self.polynomial(self.x)
        check(after(self.full) == value > 0 and max(self.x, default=0) < 1, "chosen polynomial")
        if self.n <= 8:
            check(all(after(mask) > 0 for mask in range(self.full + 1)), "induced positivity")
        self.steps += 1
        return data


def extension(h, r, full):
    check(r >= 0 and all(d <= r for d in h.degree), "invalid completion degree")
    if r == 0 or (not full and all(d == r for d in h.degree)):
        return h, tuple(range(h.n))
    layers = r if full else max(1, r - min(h.degree, default=r))
    n = h.n
    edges = {(k * n + a, k * n + b) for k in range(2 * layers) for a, b in h.edges}
    for a, deg in enumerate(h.degree):
        for j in range(layers):
            for s in range(r - deg):
                edges.add((j * n + a, (layers + (j + s) % layers) * n + a))
    g = Graph(2 * layers * n, edges)
    check(set(g.degree) <= {r}, "regular completion")
    check(all(a % n == b % n or edge(a % n, b % n) in h.index for a, b in g.edges),
          "extension projection")
    return g, tuple(v if v < n else -1 for v in range(g.n))


def two_pass(g, start, r, offer, filtered):
    fixed, permanent, lists = [0] * g.n, [], []
    perm_sets, previous_c = 0, g.full
    strike = [0] * g.n
    state = start
    k = sum(g.view(start).ends)
    while len(permanent) + len(lists) < k:
        c, b1, witness, _ = rotation_class(g, state, tuple(fixed))
        check(c & ~previous_c == 0 and c & perm_sets == 0, "permanent deletion or nesting")
        check(all(sum(fixed[v] for v in bits(g.adj[w])) < 2 for w in bits(c)), "two strikes")
        previous_c = c
        pivots = [w for w in bits(b1) if 2 * size(g.adj[w] & c) > r]
        if pivots:
            w = min(pivots, key=lambda a: (-size(g.adj[a] & c), a))
            s = g.adj[w] & c
            x = offer(tuple(bits(s)), w, 1)
            permanent.append(x)
            perm_sets |= s
        else:
            x = min(bits(c), key=lambda a: (-size(g.adj[a] & c), a))
            wset = g.adj[x] & c
            check(4 * size(wset) > r + 2 and size(wset) >= r // 2, "missing internal offer")
            lists.append((x, wset))
            for w in bits(wset):
                strike[w] += 1
                check(strike[w] <= 2, "provisional multiplicity")
        state = witness[x]
        fixed[x] += 1
    mid = g.view(state)
    check(tuple(fixed) == mid.ends, "midpoint occurrence multiset")
    old_ends = mask_of(i for i, e in enumerate(mid.ends) if e)
    mid_mask = state
    hits, union = [0] * g.n, state
    selected = list(permanent)
    for i, (x, wset) in enumerate(lists):
        f = g.view(state)
        check(f.ends[x] > 0, "provisional source missing")
        check(size(old_ends & wset) <= 1, "two adjacent midpoint endpoints")
        pivots = wset & ~old_ends if filtered else wset
        if filtered:
            targets = {f.predecessor(x, w): w for w in bits(pivots)}
            check(len(targets) == size(pivots) > 0, "injective offer size")
        else:
            targets = {min(f.targets(x, w)): w for w in bits(pivots)}
            check(2 * len(targets) >= size(pivots) > 0, "original offer size")
            if len(targets) < size(pivots):
                stats["colliding_offers"] += 1
        if filtered:
            check(4 * len(targets) >= r - 1 and 2 * len(targets) >= r - 3, "filtered size bound")
        z = offer(tuple(sorted(targets)), x, 2)
        w = targets[z]
        if z == x:
            stats["identity_choices"] += 1
        for a, p in targets.items():
            check(f.adj[p] & (1 << a), "target adjacency")
            hits[a] += 1
            if filtered and not (mid.adj[a] & (1 << p)):
                check(mid.ends[a] > 0, "new witness is not an origin edge")
                stats["decomposition_new_witnesses"] += 1
        state = g.rotation(state, x, w, z)
        union |= state
        selected.append(z)
        expected = Counter(selected + [v for v, _ in lists[i + 1:]])
        check(all(expected[v] == t for v, t in enumerate(g.view(state).ends)),
              "permanent, relocated or unprocessed occurrence lost")
        check(size(state) == size(mid_mask), "path count changed")
    jdeg = [0] * g.n
    for i in bits(union):
        a, b = g.edges[i]
        jdeg[a] += 1
        jdeg[b] += 1
    check(max(jdeg) <= 4, "union degree")
    check(max(hits) <= (4 if filtered else 8), "target recurrence")
    if filtered:
        check(all(hits[a] <= 2 + size(mid.adj[a]) for a in range(g.n)),
              "midpoint degree bound on filtered target occurrences")
    return state


def path_color(n, edges):
    # Acyclic orientation by vertex order, followed by a bipartite edge coloring.
    edges = sorted(edges)
    deg = Counter(v for e in edges for v in e)
    d = max(deg.values(), default=0)
    left = [Counter() for _ in range(n)]
    indeg = Counter()
    for a, b in edges:
        left[a][b] += 1
        indeg[b] += 1
    supply = [i for i in range(n) for _ in range(d - sum(left[i].values()))]
    demand = [i for i in range(n) for _ in range(d - indeg[i])]
    check(len(supply) == len(demand), "bipartite deficits")
    for a, b in zip(supply, demand):
        left[a][b] += 1
    remaining = set(edges)
    colors = []
    for _ in range(d):
        match = {}

        def augment(a, seen):
            for b in sorted(left[a]):
                if left[a][b] == 0 or b in seen:
                    continue
                seen.add(b)
                if b not in match or augment(match[b], seen):
                    match[b] = a
                    return True
            return False
        for a in range(n):
            check(augment(a, set()), "regular bipartite matching")
        color = set()
        for b, a in match.items():
            left[a][b] -= 1
            if (a, b) in remaining:
                color.add((a, b))
                remaining.remove((a, b))
        colors.append(color)
    check(not remaining, "missing residual edge")
    return colors


def grouped_factors(h):
    """Realize the three-forests-for-two-factors bound in the proof."""
    d = max(h.degree, default=0)
    if d == 0:
        return []
    k = (d + 1) // 2
    g, special = extension(h, 2 * k, False)
    unused = g.adj[:]
    outgoing = [set() for _ in range(g.n)]
    for v in range(g.n):
        if not unused[v]:
            continue
        trail, reverse_circuit = [v], []
        while trail:
            a = trail[-1]
            if not unused[a]:
                reverse_circuit.append(trail.pop())
                continue
            bit = unused[a] & -unused[a]
            b = bit.bit_length() - 1
            unused[a] ^= bit
            unused[b] ^= 1 << a
            trail.append(b)
        check(reverse_circuit[0] == reverse_circuit[-1], "Euler circuit open")
        for a, b in zip(reverse_circuit, reverse_circuit[1:]):
            outgoing[a].add(b)
    check(all(len(row) == k for row in outgoing), "Euler orientation")
    factors = []
    for _ in range(k):
        mate = {}

        def augment(a, seen):
            for b in sorted(outgoing[a]):
                if b in seen:
                    continue
                seen.add(b)
                if b not in mate or augment(mate[b], seen):
                    mate[b] = a
                    return True
            return False
        for v in range(g.n):
            check(augment(v, set()), "Euler factor matching")
        succ = {a: b for b, a in mate.items()}
        for a, b in succ.items():
            outgoing[a].remove(b)
        unseen, cycles = set(succ), []
        while unseen:
            v = min(unseen)
            cycle_edges = []
            while v in unseen:
                unseen.remove(v)
                cycle_edges.append(edge(v, succ[v]))
                v = succ[v]
            check(len(cycle_edges) >= 3, "short factor cycle")
            cycles.append(cycle_edges)
        factors.append(cycles)
    colors = []
    for j in range(0, k, 2):
        cuts = set()
        for factor in factors[j:j + 2]:
            opened = set()
            for circuit in factor:
                cut = next((e for e in circuit if linear(g.n, sorted(cuts | {e}))), None)
                check(cut is not None, "cycle has no acyclic cut")
                cuts.add(cut)
                opened.update(e for e in circuit if e != cut)
            colors.append(opened)
        colors.append(cuts)
    restricted = [{edge(special[a], special[b]) for a, b in color
                   if special[a] >= 0 and special[b] >= 0} for color in colors]
    flat = [e for c in restricted for e in c]
    check(len(flat) == len(set(flat)) and set(flat) == set(h.edges), "factor partition")
    check(all(linear(h.n, c) for c in restricted), "factor coloring")
    check(4 * len(restricted) <= 3 * d + 5, "factor color count")
    stats["factor_graphs"] += 1
    return restricted


def delayed_repairs(h, r, forest_edges, requests, tilt, choose):
    """Assign distinct edges at each center, including a step for every unused credit."""
    assigned = [set() for _ in range(h.n)]
    for b in requests:
        neighbors = tuple(bits(h.adj[b]))
        local = [a for a in neighbors
                 if edge(a, b) not in forest_edges and a not in assigned[b]]
        choices = local if len(local) > r - 2 else [-1]
        outcomes = []
        for new in choices:
            mult = [Q(1)] * h.n
            for a in neighbors:
                mult[a] = (tilt if a == new else 1) / (1 + (tilt - 1) / (r - 1))
            outcomes.append((Q(1, len(choices)), new, mult))
        picked = choose(outcomes)
        if picked >= 0:
            assigned[b].add(picked)
        yield b, picked


def decomposition(original, mode, full=False, last=3, certified=None):
    """Construct an edge partition using joint pairs or postponed repairs."""
    selector = Selector(original, Q(9, 4) if mode == "credit" else Q(2))
    h = original
    if original.n and len(list(original.components())) == 1 and any(nb != original.full for nb in selector.closed):
        stats["connected_nonclique_powers"] += 1
    r0 = max(h.degree, default=0)
    colors, reserve = [], set()
    for r in range(r0, last - 1, -2):
        g, special = extension(h, r, full)
        exposure, qs = [Q(0)] * g.n, [Q(0)] * h.n
        requests, pairs, forest_edges = [], [], set()
        before_x = selector.x
        denominators = [Q(1)] * h.n
        loads = [0] * h.n
        tilt = selector.tilt
        for part in g.components():
            cg = g.induced(part)
            if certified is not None and r == r0 and cg.n == original.n and cg.edges == original.edges:
                init = certified
            else:
                init = exact_start(cg)

            def offer(options, center, radius):
                stats["radius_" + str(radius)] += 1
                check(all((cg.ball(center, radius) >> z) & 1 for z in options), "offer radius")
                s = len(options)
                q = [Q(0)] * h.n
                for z in options:
                    exposure[part[z]] += Q(1, s)
                    b = special[part[z]]
                    if b < 0 or h.degree[b] < r - 1:
                        continue
                    q[b] += Q(1, s)
                    for a in bits(h.adj[b]):
                        amount = Q(2, h.degree[b]) if mode == "pair" else Q(1, r - 1)
                        q[a] += amount / s
                den = [1 + (tilt - 1) * v for v in q]
                for a in range(h.n):
                    qs[a] += q[a]
                    denominators[a] *= den[a]
                offered = []
                for z in options:
                    b = special[part[z]]
                    active = b >= 0 and h.degree[b] >= r - 1
                    pairs_here = list(combinations(bits(h.adj[b]), 2)) if active and mode == "pair" else [()]
                    for ends in pairs_here:
                        numer = [Q(1)] * h.n
                        if active:
                            numer[b] = tilt
                            if mode == "pair":
                                for a in ends:
                                    numer[a] = tilt
                            else:
                                for a in bits(h.adj[b]):
                                    numer[a] = 1 + (tilt - 1) / (r - 1)
                        offered.append((Q(1, s * len(pairs_here)), (z, b, ends),
                                        [v / d for v, d in zip(numer, den)]))
                z, b, ends = selector.select(offered)
                if b >= 0 and h.degree[b] >= r - 1:
                    if h.degree[b] == r - 1:
                        stats["selected_degree_r_minus_one"] += 1
                    requests.append(b)
                    loads[b] += 1
                    if mode == "pair":
                        pairs.append((b, ends))
                        for a in ends:
                            loads[a] += 1
                return z

            state = two_pass(cg, init, r, offer, mode != "pair")
            for i in bits(state):
                a, b = (special[part[v]] for v in cg.edges[i])
                if a >= 0 and b >= 0:
                    forest_edges.add(edge(a, b))
        internal_min = max(r // 2, (r + 2) // 4 + 1)
        eta = Q(1, r // 2 + 1) + Q(4, internal_min - 1) if mode != "pair" else Q(98, r)
        check(max(exposure) <= eta, "round exposure")
        factor = Q(1) + Q(r if mode != "pair" else 2 * r, r - 1)
        check(max(qs) <= factor * eta, "round probability budget")
        removed = set(forest_edges)
        if mode == "pair":
            for b, ends in pairs:
                removed.update(edge(b, a) for a in ends)
        else:
            stats["decomposition_double_centers"] += sum(n == 2 for n in Counter(requests).values())
            for b, picked in delayed_repairs(h, r, forest_edges, requests, tilt, selector.select):
                if picked >= 0:
                    loads[picked] += 1
                    removed.add(edge(b, picked))
                else:
                    stats["unused_opportunities"] += 1
        for a in range(h.n):
            check(selector.x[a] == before_x[a] * tilt ** loads[a] / denominators[a],
                  "prepayment or pair ledger")
        deferred = removed - forest_edges
        dg = Graph(h.n, deferred)
        check(all(d <= (2 if mode == "pair" else 1) * l for d, l in zip(dg.degree, loads)),
              "deferred degree not covered")
        colors.append(forest_edges)
        reserve |= deferred
        h = Graph(h.n, set(h.edges) - removed)
        check(max(h.degree, default=0) <= r - 2, "degree drop")
        stats[mode + "_rounds"] += 1
    tail = set(h.edges) | reserve
    colors.extend(path_color(h.n, tail) if mode == "pair" else grouped_factors(Graph(h.n, tail)))
    flat = [e for color in colors for e in color]
    check(len(flat) == len(set(flat)) and set(flat) == set(original.edges), "edge partition")
    check(all(linear(original.n, color) for color in colors), "color is not a linear forest")
    excess = max(0, len(colors) - r0 // 2)
    check(2 ** excess <= (r0 + 1) ** 12 and 2 ** max(0, excess - 48) <= (r0 + 1) ** 8,
          "explicit color bound")
    stats[mode + "_runs"] += 1
    stats[mode + "_steps"] += selector.steps


def check_forbidden(g, states):
    endpoints = [mask_of(v for v, t in enumerate(g.view(state).ends) if t) for state in states]
    r = g.degree[0]
    for forbidden in range(g.full + 1):
        a = max(size(row & forbidden) for row in g.adj)
        ball_ok = all(size(g.ball(v, 2) & forbidden) < r for v in bits(forbidden))
        sufficient = ball_ok or 2 * a < r
        auxiliary = a == 0 or r * (2 * a - 1) >= a * (5 * a - 3)
        if sufficient:
            stats["forbidden_sufficient"] += 1
        if auxiliary and not sufficient:
            check((r, a) == (2, 1), "unexpected extra forbidden-set predicate")
            stats["forbidden_extra"] += 1
        if sufficient or auxiliary:
            stats["forbidden_searches"] += 1
            check(any((bad & forbidden) == 0 for bad in endpoints), "forbidden endpoints")
        stats["forbidden_sets"] += 1


def isolated_checks():
    g, initial = hub("cubic", 6, True)
    ends = g.view(initial).ends
    check(ends[0] == 2, "isolated witness missing")
    for movable in (1, 2):
        fixed = list(ends)
        fixed[0] -= movable
        c, _, _, _ = rotation_class(g, initial, tuple(fixed), True)
        if movable == 1:
            check(sum(ends[v] for v in bits(c)) > movable, "fixed occurrence in the free set")
    fixed = list(ends)
    fixed[next(v for v in range(1, g.n) if ends[v])] -= 1
    c, _, _, _ = rotation_class(g, initial, tuple(fixed))
    check(not (g.adj[0] & c) and fixed[0] == 2, "two frozen occurrences at the same neighbor")
    # Two labels on the same isolated vertex. Exercise their successive releases,
    # also treating one label as permanently held. This need not be a Pass 1 output.
    for w in bits(g.adj[0]):
        f = g.view(initial)
        for z in f.targets(0, w):
            first = g.rotation(initial, 0, w, z)
            other = g.view(first)
            check(other.ends[0] == 1 and other.ends[z] == ends[z] + 1, "held occurrence")
            check(0 in other.targets(z, w) and g.rotation(first, z, w, 0) == initial,
                  "arrival at a position with another fixed label")
            for p in bits(g.adj[0]):
                for t in other.targets(0, p):
                    second = g.view(g.rotation(first, 0, p, t))
                    expected = list(ends)
                    expected[0] -= 2
                    expected[z] += 1
                    expected[t] += 1
                    check(list(second.ends) == expected, "second provisional label")
                    if p == w:
                        check(t == 0, "identity at previous attachment")
                    stats["double_label_cases"] += 1

    # Freeze the held label at the isolate and the relocated label at z.
    # Both are now at distinct graph neighbors of the first pivot.
    first_pivot, second_pivot = tuple(bits(g.adj[0]))[:2]
    z = g.view(initial).predecessor(0, first_pivot)
    first = g.rotation(initial, 0, first_pivot, z)
    f1 = g.view(first)
    fixed = list(f1.ends)
    other_end = next(v for v, n in enumerate(fixed) if n and v not in (0, z))
    fixed[other_end] -= 1
    c, _, _, _ = rotation_class(g, first, tuple(fixed))
    check(fixed[0] == fixed[z] == 1 and 0 != z and
          all(g.adj[first_pivot] & (1 << a) for a in (0, z)) and
          c and not c & (1 << first_pivot), "mixed neighboring freezes on the isolate graph")

    # On release of the second copy, the new forest edge is an oriented
    # witness for an identity. The pivot is outside the original endpoint set.
    check(ends[first_pivot] == 0 and not (g.view(initial).adj[0] & (1 << first_pivot)) and
          f1.adj[0] & (1 << first_pivot) and f1.predecessor(0, first_pivot) == 0,
          "noninitial filtered witness on the isolate graph")

    # Move both copies away and then select the same center on both reverse
    # moves. In this reverse trace both pivots pass the midpoint filter.
    t = f1.predecessor(0, second_pivot)
    second = g.rotation(first, 0, second_pivot, t)
    mid = g.view(second)
    check(mid.ends[first_pivot] == mid.ends[second_pivot] == 0 and
          mid.predecessor(t, second_pivot) == f1.predecessor(z, first_pivot) == 0 and
          g.rotation(second, t, second_pivot, 0) == first and
          g.rotation(first, z, first_pivot, 0) == initial, "two selections at one center")
    forest_edges = {g.edges[i] for i in bits(initial)}
    tilt, neighbors = Q(9, 4), tuple(bits(g.adj[0]))
    for order in ((i, j) for i in neighbors for j in neighbors if i != j):
        choices = iter(order)
        credit = {a: (1 + (tilt - 1) / 2) ** 2 for a in neighbors}

        def use_credit(outcomes):
            picked = next(choices)
            check(all(sum(p * m[a] for p, _, m in outcomes) <= 1 for a in neighbors),
                  "conditional mean at a double repair")
            probability, _, mult = next(row for row in outcomes if row[1] == picked)
            check(probability == Q(1, 3 if picked == order[0] else 2), "double repair list size")
            for a in neighbors:
                credit[a] *= mult[a]
            return picked

        repairs = list(delayed_repairs(g, 3, forest_edges, [0, 0], tilt, use_credit))
        check(repairs == [(0, a) for a in order] and
              all(credit[a] == (tilt if a in order else 1) for a in neighbors),
              "two prepaid repairs at the same center")
    g = Graph(6, cl_edges(range(3)) | cl_edges(range(3, 6)))
    st = g.encode(path_edges(range(3)) | path_edges(range(3, 6)))
    once, _, _, _ = rotation_class(g, st, (1, 0, 0, 0, 0, 0))
    twice, _, _, _ = rotation_class(g, st, (1, 0, 1, 0, 0, 0))
    check((once & 2) and not (twice & 2) and twice, "mixed neighboring freeze labels")
    g = cycle(3)
    state = g.encode([(0, 1), (1, 2)])
    check(g.view(state).targets(0, 2) == (1,), "opposite endpoint pivot")
    g = Graph(2, [(0, 1)])
    check(g.view(1).targets(0, 1) == (0,), "single-edge identity")


def bridge_chain():
    # Two subdivided-K4 caps and three K4-e beads.
    g_edges, ports, n = set(), [], 0
    for cap in (True, False, False, False, True):
        g_edges.update(cl_edges(range(n, n + 4)) - {(n, n + 1)})
        if cap:
            g_edges.update({(n, n + 4), (n + 1, n + 4)})
            ports.append((n + 4, n + 4))
            n += 5
        else:
            ports.append((n, n + 1))
            n += 4
    g_edges.update(edge(last[1], nxt[0]) for last, nxt in zip(ports, ports[1:]))
    g = Graph(n, g_edges)
    check(set(g.degree) == {3} and g.ball(0, 6) != g.full, "long cubic chain")
    return g


def log_certificates():
    # Integer powers certify the three logarithmic tilt bounds.
    lam = Q(9, 4)
    check(lam ** 7 > 4 ** 4, "initial tilt allowance")
    check(lam ** 791 > 2 ** 925 and lam ** 7907 > 2 ** 9250, "coefficients of L")
    check(2 ** 75 > lam ** 64, "saving from stopping early")
    u = Q(1, 3)
    lo = 2 * (u + u ** 3 / 3)
    hi = lo + 2 * u ** 5 / (5 * (1 - u ** 2))
    check(lo > Q(69, 100) and hi < Q(7, 10), "natural logarithm enclosure")
    check(110 ** 5 < 2 ** 34, "tangent ordinate")
    check(Q(20, 3) / (110 * lo) < Q(9, 100), "tangent slope")
    check(Q(20, 3) * (Q(34, 5) - Q(10, 7)) + Q(289, 24) < 48, "global intercept")
    for r in range(3, 7):
        check(2 * (r // 2 - 1) >= r - 3, "parity seed")
        check((2 * r - 1) * (r - 4) + r + 2 == 2 * (r - 1) * (r - 3),
              "round-cost identity")
    # Numerical sweep complements the exact all-degree estimates.
    running = {0: 0.0, 1: 0.0}
    for d in range(1, 2049):
        level = log2(d + 1)
        if d >= 7:
            w = max(d // 2, (d + 2) // 4 + 1)
            eta = Q(1, d // 2 + 1) + Q(4, w - 1)
            cost = (1 + Q(d, d - 1)) * eta
            check(cost <= Q(20, d - 4), "round probability bound")
            running[d % 2] += float(cost)
        check(running[d % 2] <= 10 * log(d + 1), "parity harmonic sum")
        k = (d + 1) // 2
        blocks = 3 * (k // 2) + 2 * (k % 2)
        check(4 * blocks <= 3 * d + 5, "two-factor grouping")
        if d < 37:
            check(blocks <= d // 2 + 12 * level, "small-degree headline")
        else:
            s = 36 + d % 2
            budget = log(4, float(lam)) + (6 + 10 * (float(lam) - 1)) * log(d + 1, float(lam))
            budget -= 10 * (float(lam) - 1) * log(s - 4, float(lam))
            check((d - s) / 2 + .75 * (s + budget) + 1.25 <= d / 2 + 12 * level - 28,
                  "intermediate degree estimate")
        if level >= 8:
            s = 4 + int(16 * level)
            while s < 16 * level + 4 or s % 2 != d % 2:
                s += 1
            check(16 * level + 4 <= s < 16 * level + 6 and s < d, "stopping bound")
            budget = 1.75 + 15.82 * level - (32 / 3) * log2(s - 4)
            check(s + budget + 1 <= 32 * level, "residual size")
            end = (d - s) / 2 + (s + budget) / 2 + 12 * log2(s + budget + 1) - 28
            check(end <= d // 2 + 8 * level + 48, "large-degree headline")
    for d in range(3, 97):
        rounds = list(range(d, 2, -2))
        n = d + 1
        forced = sum(n // r for r in rounds)
        check(Q(forced, n) >= sum(Q(1, r) for r in rounds) - Q(len(rounds), n),
              "block-offer lower bound")
    for t in range(2, 20, 2):
        r = 2 * t + 1
        copies = 2 * r
        h = copies * t // 2
        e = copies * t * (t + 1) // 2
        check(e == (t + 1) * h and 2 * e >= r * (h + 1) and t == r // 2,
              "aggregate sharpness example")
    # The first difference grows for L>=8; the second bound is affine in L.
    check(2 ** 8 - 1 > 16 * 8 + 6 and 2 ** 8 * lo > 16, "large-degree derivative")
    check(16 + Q(791, 50) < 32 and 7 + Q(7, 4) < 4 * Q(32, 3), "residual affine envelope")
    # For the optimum tilt the derivative numerator is 10(t ln(t)-t+1)-6.
    check(10 * (2 * hi - 1) < 6 and 10 * (3 * (2 * Q(1, 2)) - 2) > 6,
          "tilt derivative changes sign between two and three")


def main():
    all_small()
    for g in regular_suite():
        states = list(g.hamilton_paths())
        check(bool(states), "suite graph lacks certified Hamilton path")
        audit_all(g, states)
        if g.n <= 10:
            check_forbidden(g, states)
    for kind, count in (("cubic", 3), ("quartic", 2)):
        g, state = hub(kind, count)
        audit_all(g, all_hub_starts(g, count))
        if kind == "quartic":
            check(g.ball(0, 2) == g.full and sum(g.view(state).ends) == g.degree[0] - 2,
                  "radius-two obstruction")
    # A full two-component rotation class, including fixed ends on both components.
    multi = Graph(8, cl_edges(range(4)) | cl_edges(range(4, 8)))
    tetra = Graph(4, cl_edges(range(4)))
    paths = [[tetra.edges[i] for i in bits(st)] for st in tetra.hamilton_paths()]
    starts = (multi.encode(a + [(v + 4, w + 4) for v, w in b]) for a, b in product(paths, paths))
    audit_all(multi, starts)
    radius_six()
    isolated_checks()
    edgeless = Graph(3, [])
    for full in (False, True):
        completion, special = extension(edgeless, 0, full)
        check(completion is edgeless and special == (0, 1, 2), "degree-zero completion")
    for r in (3, 4, 5):
        h = Graph(r + 2, cl_edges(range(r + 1)) - {(0, 1)})
        for full in (False, True):
            extension(h, r, full)
    for mode in ("pair", "credit"):
        for g, full in [(Graph(0, []), False), (Graph(3, []), False), (Graph(2, [(0, 1)]), False),
                        (cycle(5), False), (Graph(4, cl_edges(range(4))), True),
                        (Graph(5, cl_edges(range(5))), False),
                        (Graph(6, cl_edges(range(6))), False), (multi, False),
                        (Graph(5, cl_edges(range(4)) - {(0, 1)}), True),
                        (regular_suite()[4], False)]:
            decomposition(g, mode, full)
        g, minimum = hub("cubic", 3)
        decomposition(g, mode, certified=minimum)
        decomposition(bridge_chain(), mode)
        # Also exercise stopping before the final eligible rounds.
        decomposition(Graph(6, cl_edges(range(6))), mode, last=5)
    check(stats["connected_nonclique_powers"] >= 2 and stats["selected_degree_r_minus_one"] > 0,
          "fixed power or nonregular repair test missing")
    for n in range(3, 12):
        grouped_factors(Graph(n, cl_edges(range(n))))
        grouped_factors(Graph(n + 1, cl_edges(range(n)) - {(0, 1)}))
    log_certificates()
    check(stats["identity_choices"] and stats["radius_1"] and stats["radius_2"], "missing branch coverage")
    print("Small regular graph inputs: {} (all labeled through order 5, one per isomorphism class at order 6).".format(
        stats["small_graphs"]))
    print("Complete rotation classes: {:,}; forest/class representatives checked: {:,}.".format(
        stats["classes"], stats["representatives"]))
    print("Least max internal degree/r when the boundary alternative failed: {} (finite suite).".format(
        worst_internal))
    print("Forbidden subsets scanned: {:,}; sufficient condition: {}; witnessing-forest searches: {} "
          "(including {} extra with r=2, a=1).".format(stats["forbidden_sets"], stats["forbidden_sufficient"],
          stats["forbidden_searches"], stats["forbidden_extra"]))
    print("34-vertex isolate: {} successive double-occurrence move cases; mixed neighboring freezes, "
          "arrival at a fixed occurrence, a noninitial filtered witness, and two repairs at one "
          "double-selected center passed.".format(stats["double_label_cases"]))
    for mode in ("pair", "credit"):
        label = "Unfiltered pair (exact 2/d_b)" if mode == "pair" else "Filtered postponed-repair credit"
        print("{}: {} decompositions, {} peeling rounds, {} rational Shearer updates.".format(
            label, stats[mode + "_runs"], stats[mode + "_rounds"], stats[mode + "_steps"]))
    print("Totals: {} decompositions, {} peeling rounds, {} exact rational Shearer updates.".format(
        stats["pair_runs"] + stats["credit_runs"], stats["pair_rounds"] + stats["credit_rounds"],
        stats["pair_steps"] + stats["credit_steps"]))
    print("End-to-end credit runs: {} unused-opportunity cancellation; {} double-selected centers; "
          "{} noninitial filtered witness edges.".format(stats["unused_opportunities"],
          stats["decomposition_double_centers"], stats["decomposition_new_witnesses"]))
    print("Pass 2 identities selected: {}. Both offer radii, maximum-degree drops to at most r-2 "
          "and edge partitions passed.".format(
        stats["identity_choices"]))
    print("Connected noncomplete index powers: {}; selected centers of degree r-1: {}.".format(
        stats["connected_nonclique_powers"], stats["selected_degree_r_minus_one"]))
    print("Grouped cycle-factor colorings checked on {} nonempty graphs.".format(stats["factor_graphs"]))
    print("Constants: exact integer-power and rational certificates; floating-point sweep for degrees 1..2048 passed.")


if __name__ == "__main__":
    main()
