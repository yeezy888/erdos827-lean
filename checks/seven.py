#!/usr/bin/env python3
"""Independent check of the seven-parameter selection lemma, by integer elimination.
Python 3.10+ standard library. All loops are finite. See the paper for the identities.
"""
from itertools import combinations as choose
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

V = tuple(range(7))
E, T, Q, F = [list(choose(V, k)) for k in (2, 3, 4, 5)]
N, M = len(T), len(E)


def tri(*v):
    return T.index(tuple(sorted(v)))


# All possible witnesses for a tie on each five-set.
POOLS = [[(i, j) for i, j in choose([tri(*t) for t in choose(f, 3)], 2)
          if len(set(T[i] + T[j])) == 5] for f in F]
assert all(len(p) == 15 for p in POOLS)


def words(s=()):
    """A positive four-sum stays positive under coordinatewise increase."""
    if len(s) == len(Q):
        yield s
        return
    if not any(t > 0 and all(a <= b for a, b in zip(q, Q[len(s)]))
               for q, t in zip(Q, s)):
        yield from words(s + (-1,))
    yield from words(s + (1,))


def consequences(signs):
    sig = dict(zip(Q, signs))

    def rule(i, a, b, c, d):
        # Forced sign of x_a + x_b - x_c - x_d.
        return sig[tuple(sorted((i, a, b, d)))] * (1 if (c-a)*(c-b) > 0 else -1)

    table = {}
    for p in POOLS:
        for t, u in p:
            i, = set(T[t]) & set(T[u])
            a, b = sorted(set(T[t]) - {i})
            c, d = sorted(set(T[u]) - {i})
            k = rule(i, a, b, c, d)
            if not (rule(i, a, b, d, c) == k == -rule(i, c, d, a, b)
                    == -rule(i, c, d, b, a)):
                continue
            if (k > 0 and a < c and b < d) or (k < 0 and a > c and b > d):
                continue
            table[t, u] = []
            for j in V:
                if j not in (i, a, b, c, d):
                    h, l = tri(j, a, b), tri(j, c, d)
                    table[t, u].append((l, h) if k*(j-i) > 0 else (h, l))
    return table


def insert(g, i, j, strict=True):
    """Insert i < j (or i <= j) into the reflexive closure g."""
    if strict and g[j] >> i & 1:
        return False
    if not (g[i] >> j & 1):
        for k in range(N):
            if g[k] >> i & 1:
                g[k] |= g[j]
    return True


def patterns(signs):
    graph = [1 << i for i in range(N)]
    for q, s in zip(Q, signs):
        ids = [tri(*t) for t in choose(q, 3)][::s]
        for i, j in zip(ids, ids[1:]):
            if not insert(graph, i, j):
                return set()
    rel = consequences(signs)
    pool = [[p for p in options if p in rel] for options in POOLS]
    result = set()

    def visit(g, todo):
        pending = []
        for z in todo:
            candidates = []
            for i, j in pool[z]:
                if g[i] == g[j]:
                    break
                if not (g[i] >> j & 1 or g[j] >> i & 1):
                    candidates.append((i, j))
            else:
                if not candidates:
                    return
                pending.append((z, candidates))
        if not pending:
            result.add(tuple((i, j) for i, j in choose(range(N), 2) if g[i] == g[j]))
            return
        z, options = min(pending, key=lambda t: len(t[1]))
        for i, j in options:
            h = g.copy()
            assert insert(h, i, j, False) and insert(h, j, i, False)
            # Two previously incomparable classes are merged. Every cross
            # pair of their members must pass the same tie tests.
            cross = [(a, b) for a, b in choose(range(N), 2)
                     if h[a] == h[b] and g[a] != g[b]]
            if all(p in rel and all(insert(h, x, y) for x, y in rel[p]) for p in cross):
                visit(h, [k for k, _ in pending if k != z])

    visit(graph, range(len(F)))
    return result


# Columns are the 21 interval logs D, the 21 edge logs W and the 35 sum logs H.
def edge(i, j):
    return E.index(tuple(sorted((i, j))))


def gap(i, j, a, b):
    return (edge(a, b), M + edge(i, j), 2*M + Q.index(tuple(sorted((i, j, a, b)))))


def diff(p, q):
    return tuple(int(i in p) - int(i in q) for i in range(2*M + len(Q)))


def equations(t, u):
    i, = set(T[t]) & set(T[u])
    a, b = sorted(set(T[t]) - {i})
    c, d = sorted(set(T[u]) - {i})
    yield diff([M + edge(*e) for e in choose(T[t], 2)],
               [M + edge(*e) for e in choose(T[u], 2)])
    for x, y in ((a, b), (b, a)):
        for j, k in ((c, d), (d, c)):
            # Subtract the score of the common intermediate triple i,x,j.
            yield diff(gap(i, x, y, j), gap(i, j, k, x))


EQ = {p: list(equations(*p)) for pool in POOLS for p in pool}
POS = [diff([edge(i, j)], [edge(*e)])[:M] for i, j in E if j-i > 1
       for e in ((i+1, j), (i, j-1))]


def contradiction(pattern):
    """Each row is a homogeneous equation. The first len(POS) unknowns
    are the strictly positive differences of nested interval logs.
    Find an equation involving only these unknowns with all coefficients
    nonnegative and at least one positive.
    """
    basis = {}
    offset = len(POS)

    def eliminate(row, lead, col):
        # Subtract a multiple of the equality lead and clear denominators.
        a, b = lead[col], row[col]
        v = {j: a*u for j, u in row.items()}
        for j, x in lead.items():
            v[j] = v.get(j, 0) - b*x
            if not v[j]:
                del v[j]
        g = gcd(*v.values())
        return {k: x//g for k, x in v.items()} if g > 1 else v

    def add(r, slot=None):
        row = {j+offset: x for j, x in enumerate(r) if x}
        if slot is not None:
            row[slot] = -1
        while row:
            j = max(row)
            if j not in basis:
                basis[j] = row if row[j] > 0 else {k: -x for k, x in row.items()}
                return
            row = eliminate(row, basis[j], j)

    for p in pattern:
        for r in EQ[p]:
            add(r)
    for slot, r in enumerate(POS):
        add(r, slot)

    # Keep equations on the strictly positive variables alone.
    b = {j: row for j, row in basis.items() if j < offset}
    for j in sorted(b):
        for i in b:
            if i != j and j in b[i]:
                b[i] = eliminate(b[i], b[j], j)

    # The pivot rule only searches for a certificate. The returned
    # contradiction is always a nonzero nonnegative equation.
    for _ in range(500):
        i = min(j for j in b if sum(b[j].values()) > 0)
        r = b.pop(i)
        if all(x > 0 for x in r.values()):
            assert r and max(r) < offset
            return True
        j = min(k for k, x in r.items() if x < 0)
        assert j not in b
        b[j] = {k: -x for k, x in r.items()}
        for k in b:
            if k != j and j in b[k]:
                b[k] = eliminate(b[k], b[j], j)
    raise RuntimeError("Failed to produce a certificate")


if __name__ == "__main__":
    checked = set()
    total = count = active = 0
    for signs in words():
        total += 1
        matches = patterns(signs)
        if matches:
            active += 1
            print("".join("+" if s > 0 else "-" for s in signs), len(matches), flush=True)
            count += len(matches)
        for p in sorted(matches):
            if p not in checked:
                assert contradiction(p)
                checked.add(p)
    print("Sign words, active words, patterns with and without signs:",
          total, active, count, len(checked))
    print("PASS: all remaining patterns imply a positive sum equal to zero.")

