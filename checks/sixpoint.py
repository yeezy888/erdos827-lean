#!/usr/bin/env python3
"""Finite certificate for six points in general position.

The program rules out thirteen simultaneous simple four-sets on six
labels. The two unprescribed four-sets can intersect in two or three
labels. It needs only the Python 3.10+ standard library.
Run without -O.  It reads no files and uses no external solver.

Angle variables are in R/Z, i.e. directions of lines divided by pi.
An edge index j also indexes the complementary four-set V minus edges[j].
The value -1 means an unprescribed set, on which no simplicity is imposed.
"""

import heapq
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations as cb
from itertools import pairwise, product
from itertools import permutations as pm
from math import gcd, lcm

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")

# 1. Integral row lattice and excluded directions.
V = tuple(range(6))
edges = list(cb(V, 2))
es = {p: i for i, p in enumerate(edges)}
q2e = [tuple(es[p] for p in cb([t for t in V if t not in e], 2)) for e in edges]
comp = {
    (i, b): es[tuple(k for k in V if k not in edges[i] + edges[b])]
    for i in range(15)
    for b in q2e[i]
}


def e(a, b):
    return es[min(a, b), max(a, b)]


def theta(*p):
    r = [0] * 15
    for j in p:
        if j >= 0:
            r[j] += 1
        else:
            r[~j] -= 1
    return tuple(r)


def cell(a, b, c, d):
    return theta(e(a, c), e(a, d), ~e(b, c), ~e(b, d))


eq = {(i, b): cell(*edges[b], *edges[comp[i, b]]) for i in range(15) for b in q2e[i]}
no = []
for a, b, c in cb(V, 3):
    for t, v, w in ((a, b, c), (b, c, a), (c, a, b)):
        no.append(theta(e(t, v), ~e(t, w)))
for a, b, c, d in cb(V, 4):
    for u, v, w in ((b, c, d), (c, d, b), (d, b, c)):
        no.append(theta(e(a, v), e(u, w), ~e(a, w), ~e(u, v)))


def sub(r, a, s):
    return tuple(v - a * w for v, w in zip(r, s))


def neg(r):
    return tuple(-v for v in r)


def add(B, r):
    B = B.copy()
    for i in range(15):
        if not r[i]:
            continue
        if r[i] < 0:
            r = neg(r)
        if i not in B:
            B[i] = r
            return B
        s = B[i]
        if s[i] == 1:
            r = sub(r, r[i], s)
            continue
        while r[i]:
            if s[i] >= r[i]:
                s, r = r, sub(s, s[i] // r[i], r)
            else:
                r = sub(r, r[i] // s[i], s)
        B[i] = s
    return B


def belongs(B, r):
    for i in range(15):
        if r[i]:
            if i not in B or r[i] % B[i][i]:
                return False
            r = sub(r, r[i] // B[i][i], B[i])
    return True


def OK(B, items, forb=no):
    return all(not belongs(B, row) for row in forb) and all(
        not belongs(B, eq[i, c]) for i, b in items for c in q2e[i] if c != b
    )


def lattice(items, B=None):
    if B is None:
        B = {}
    for i, b in items:
        B = add(B, eq[i, b])
    return B


# 2. All simple five-sets and all consistent gluings.
def five():
    # The five points are 0 through 4. For each missing index choose the
    # common pair. A repeated common pair is impossible. A repeated swapped
    # pair is ruled out separately by the rectangular hyperbola lemma.
    I = range(5)
    cols = [e(i, 5) for i in I]
    reject = set()
    for order in pm(I):
        v = [0] * 5
        for i in range(5):
            # Neighbouring consecutive triples miss exactly i in union
            v[order[i]] = e(order[(i + 2) % 5], order[(i + 3) % 5])
        reject.add(tuple(v))
    assert len(reject) == 12
    ans = []
    for choice in product(*(q2e[c] for c in cols)):
        if len(set(choice)) != 5 or choice in reject:
            continue
        assigned = list(zip(cols, choice))
        if len({comp[p] for p in assigned}) != 5:
            continue
        L = lattice(assigned)
        if OK(L, assigned):
            ans.append(choice)
    return ans


# The three unprescribed cells at the first stage are the pairs of
# core labels. Each deleted outer label leaves a fully simple five-set.
core = (0, 1, 2)
outer = (3, 4, 5)
actions = []
for g in (p + q for p in pm(core) for q in pm(outer)):
    actions.append(tuple(e(g[i], g[j]) for i, j in edges) + (-1,))


def transform(v, g):
    r = [-1] * 15
    for j in range(15):
        r[g[j]] = g[v[j]]
    return tuple(r)


def canonical(v):
    return min(transform(v, g) for g in actions)


# Projections of the five-label tables onto the three shared cells.
# Keep one representative under permutations preserving each part.
def center(A):
    I = [e(a, b) for a, b in cb(outer, 2)]
    options = [defaultdict(list) for _ in V]
    for a in outer:
        p = [i for i in V if i != a] + [a]
        for w in A:
            b = [e(p[edges[t][0]], p[edges[t][1]]) for t in w]
            options[a][tuple(b[3:])].append([(e(a, i), b[i]) for i in core])
    for s in product(*(q2e[t] for t in I)):
        base = list(zip(I, s))
        v = tuple(dict(base).get(j, -1) for j in range(15))
        if canonical(v) != v:
            continue
        opt = [options[a][tuple(v[e(a, b)] for b in outer if b != a)] for a in outer]
        if all(opt):
            yield base, sorted(opt, key=len)


def slots(items):
    return {(b, t) for q, b in items for t in edges[comp[q, b]]}


# Attach the three lists of three new cells. Then add one core cell,
# trying every possible choice for the thirteenth prescribed four-set.
def attach(base, opt, stats):
    stabilizer = [g for g in actions if all((g[i], g[b]) in base for i, b in base)]

    def dfs(r, L, used, t):
        if t == len(opt):
            stats["twelve"] += 1
            w = tuple(dict(r).get(j, -1) for j in range(15))
            if any(transform(w, g) < w for g in stabilizer):
                return
            stats["classes12"] += 1
            for i, j in cb(core, 2):
                z = e(i, j)
                for b in q2e[z]:
                    item = [(z, b)]
                    if used & slots(item):
                        continue
                    m = lattice(item, L)
                    if OK(m, r + item):
                        a = list(w)
                        a[z] = b
                        stats["thirteen"] += 1
                        yield canonical(a)
            return
        for extra in opt[t]:
            y = slots(extra)
            if used & y or len(y) != 2 * len(extra):
                continue
            M = lattice(extra, L)
            if OK(M, r + extra):
                yield from dfs(r + extra, M, used | y, t + 1)

    L = lattice(base)
    if OK(L, base) and len(slots(base)) == 2 * len(base):
        yield from dfs(base, L, slots(base), 0)


# On a five-set with a repeated exchanged pair, either every recorded
# exchange is that pair, or two antipodal pairs are present. The latter
# exchange one another when either of the two other labels is omitted.
# The unprescribed cells themselves are never assumed to be rainbow.
def repeats(v, indices=core):
    for i in indices:
        known = {
            k: edges[comp[e(i, k), v[e(i, k)]]]
            for k in V
            if k != i and v[e(i, k)] != -1
        }
        for x, y in cb(known, 2):
            if known[x] != known[y]:
                continue
            a, b = known[x]
            single = all(pair == (a, b) for pair in known.values())
            double = all(
                (u in (x, y) and known[u] == (a, b))
                or (u in (a, b) and known[u] == (x, y))
                for u in known
            )
            if not (single or double):
                return False
    return True


def adjacent(choices):
    stats = Counter()
    reps = set()
    for base, opt in center(choices):
        stats["bases"] += 1
        for v in attach(base, opt, stats):
            reps.add(v)
    assert len(choices) == 1104
    assert (
        stats["bases"],
        stats["twelve"],
        stats["classes12"],
        stats["thirteen"],
        len(reps),
    ) == (6, 10128, 6255, 9922, 9877)
    print(
        "Five-sets:",
        len(choices),
        "gluing counts:",
        stats,
        "orbits:",
        len(reps),
        flush=True,
    )
    clean = [v for v in sorted(reps) if repeats(v)]
    print("After repeat test:", len(clean), flush=True)
    assert len(clean) == 6263
    return clean


# Case II. Leave cells 01 and 23 unprescribed. Deleting either 4 or 5
# leaves a fully simple five-set. The two tables share only cell 45.
def paired_actions():
    for g in pm(V):
        if {g[4], g[5]} == {4, 5} and {g[0], g[1]} in ({0, 1}, {2, 3}):
            yield tuple(e(g[i], g[j]) for i, j in edges) + (-1,)


def pair_stars(choices, group):
    options = defaultdict(list)
    for b in choices:
        options[b[4]].append(b[:4])
    h = (0, 1, 2, 3, 5, 4)
    swap = tuple(e(h[i], h[j]) for i, j in edges) + (-1,)
    for a in choices:
        for b in options[a[4]]:
            v = [-1] * 15
            for i in range(5):
                v[e(i, 5)] = a[i]
            for i in range(4):
                v[e(i, 4)] = swap[b[i]]
            v = tuple(v)
            if all(transform(v, g) >= v for g in group):
                yield v


def disjoint(choices):
    group = list(paired_actions())
    assert len(group) == 16
    cells = [e(0, 2), e(0, 3), e(1, 3), e(1, 2)]
    counts = Counter()
    keep = []

    def extend(v, B, items, used, t):
        counts[t] += 1
        if t == len(cells):
            yield tuple(v)
            return
        q = cells[t]
        for b in q2e[q]:
            s = slots([(q, b)])
            if used & s:
                continue
            v[q] = b
            if not repeats(v, edges[q]):
                continue
            r = items + [(q, b)]
            C = add(B, eq[q, b])
            if OK(C, r):
                yield from extend(v, C, r, used | s, t + 1)
        v[q] = -1

    for v in pair_stars(choices, group):
        counts["base"] += 1
        items = [(i, b) for i, b in enumerate(v) if b >= 0]
        B = lattice(items)
        used = slots(items)
        if len(used) != 18 or not OK(B, items):
            continue
        # Only the stabilizer of the nine-cell assignment can be used
        # at this point. Other symmetries were used in pair_stars.
        stab = [g for g in group if transform(v, g) == v]
        for w in extend(list(v), B, items, used, 0):
            assert repeats(w, range(4))
            if all(transform(w, g) >= w for g in stab):
                keep.append(w)
    print("Disjoint gluing counts:", counts, "orbits:", len(keep), flush=True)
    assert (counts["base"], counts[0], counts[4], len(keep)) == (
        12904,
        6550,
        5178,
        5138,
    )
    assert len(set(keep)) == len(keep)
    return sorted(keep)


# 3. Diagonalizing an integer matrix with unimodular operations.
def diagonal(rows):
    # y=Vx (y original phases). D x=0, mod 1. Not necessarily Smith order.
    V = [[int(i == j) for j in range(15)] for i in range(15)]
    # Keep V as columns.
    M = [list(row) for row in rows]
    i = 0
    while i < len(M) and i < 15:
        best = 0
        for j in range(i, len(M)):
            for k in range(i, 15):
                v = abs(M[j][k])
                if v and (best == 0 or v < best):
                    best = v
                    rr = j
                    cc = k
                    if v == 1:
                        break
            if best == 1:
                break
        if best == 0:
            break
        M[rr], M[i] = M[i], M[rr]
        for r in M:
            r[i], r[cc] = r[cc], r[i]
        V[i], V[cc] = V[cc], V[i]
        if M[i][i] < 0:
            M[i] = [-t for t in M[i]]
        v = M[i][i]
        hasrem = False
        for j in range(i + 1, len(M)):
            if M[j][i]:
                q = M[j][i] // v
                M[j] = [a - q * b for a, b in zip(M[j], M[i])]
                hasrem = hasrem or M[j][i] != 0
        for j in range(i + 1, 15):
            if M[i][j]:
                q = M[i][j] // v
                for r in M:
                    r[j] -= q * r[i]
                V[j] = [a - q * b for a, b in zip(V[j], V[i])]
                hasrem = hasrem or M[i][j] != 0
        if not hasrem:
            i += 1
    assert all(M[a][b] == 0 or a == b < i for a in range(len(M)) for b in range(15))
    assert all(M[j][j] > 0 for j in range(i))
    return [M[j][j] for j in range(i)], V


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def solve_angles(v):
    rows = [eq[i, b] for i, b in enumerate(v) if b >= 0] + [theta(0)]
    bad = no + [eq[i, c] for i, b in enumerate(v) if b >= 0 for c in q2e[i] if c != b]
    diag, A = diagonal(rows)
    # discard principal roots and retain only forms depending on the torsion subgroup
    free = A[len(diag) :]
    D = [(d, z) for d, z in zip(diag, A) if d > 1]
    M = lcm(*(d for d, z in D))
    bs = [b for b in bad if all(not dot(b, z) for z in free)]
    if not bs:
        return free, M, D, [None]
    bs2 = [tuple((dot(b, z) * (M // d)) % M for d, z in D) for b in bs]
    ret = []
    for x in product(*(range(d) for d, z in D)):
        if all(dot(b, x) % M for b in bs2):
            ret.append(x)
    return free, M, D, ret


def solutions(v):
    free, M, D, ret = solve_angles(v)
    if ret == [None]:
        ret = list(product(*(range(d) for d, z in D)))
    for x in ret:
        h = tuple(
            sum(z[i] * t * (M // d) for (d, z), t in zip(D, x)) % M for i in range(15)
        )
        assert all(
            sum(r * y for r, y in zip(eq[i, b], h)) % M == 0
            for i, b in enumerate(v)
            if b >= 0
        )
        assert all(
            dot(eq[i, b], w) == 0 for w in free for i, b in enumerate(v) if b >= 0
        )
        yield free, M, h


# 4. Arithmetic in the cyclotomic field. Last exponent is that of zeta_M.
@lru_cache(None)
def cyclo(n):
    u = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            p = cyclo(d)
            z = [0] * (len(u) - len(p) + 1)
            for k in range(len(z) - 1, -1, -1):
                z[k] = u[k + len(p) - 1]
                for j, a in enumerate(p):
                    u[k + j] -= z[k] * a
            assert not any(u)
            u = z
    return u


@lru_cache(None)
def powers(M):
    phi = cyclo(M)
    r = []
    p = [1] + [0] * (len(phi) - 2)
    for i in range(M):
        r.append(tuple((j, a) for j, a in enumerate(p) if a))
        p = [0] + p
        v = p.pop()
        for j in range(len(p)):
            p[j] -= v * phi[j]
    assert p == [1] + [0] * (len(phi) - 2)
    return r


def zv(a, b):
    return tuple(x + y for x, y in zip(a, b))


def dv(a, b):
    return tuple(x - y for x, y in zip(a, b))


def reduce_coeff(A, M):
    R = {}
    table = powers(M)
    for e, v in A.items():
        if not v:
            continue
        for j, k in table[e[-1] % M]:
            a = e[:-1] + (j,)
            R[a] = R.get(a, 0) + v * k
    return {a: c for a, c in R.items() if c}


def normalize(A):
    if not A:
        return {}
    exps = tuple(map(min, zip(*A)))[:-1] + (0,)
    d = gcd(*A.values())
    if A[max(A)] < 0:
        d = -d
    return {dv(k, exps): v // d for k, v in A.items() if v}


def uv(A):
    # Every coefficient has already been reduced modulo Phi_M. Nonzero
    # times a single Laurent monomial cannot vanish on the torus.
    assert all(A.values())
    return len({a[:-1] for a in A}) == 1


def get_equations(v, F, M, h):
    Q = [tuple(f[j] for f in F) + (h[j],) for j in range(15)]
    W = []
    # Let a label a be origin. Then z_b=q_ab * conjugate(z_b).
    # The three ratios of conjugate-coordinate differences round b,c,d must multiply to one.
    for a, b, c, d in cb(V, 4):
        terms = {}
        for cycle, sign in [((b, c, d, b), 1), ((d, c, b, d), -1)]:
            factors = [(Q[e(a, j)], Q[e(j, k)]) for j, k in pairwise(cycle)]
            for i, j, k in product((0, 1), repeat=3):
                z = zv(zv(factors[0][i], factors[1][j]), factors[2][k])
                terms[z] = terms.get(z, 0) + sign * (-1) ** (i + j + k)
        g = normalize(reduce_coeff(terms, M))
        if g:
            W.append(g)
    return W


def forbid(v, F, M, h):
    # X^u*zeta^b != 1 implies that its m-th roots also differ from 1.
    # Every returned pair (v,k) gives the nonvanishing X^v-zeta^(-k).
    bad = no + [eq[i, c] for i, b in enumerate(v) if b >= 0 for c in q2e[i] if c != b]
    out = set()
    for r in bad:
        u = tuple(dot(r, f) for f in F)
        b = dot(r, h) % M
        if not any(u):
            assert b
            continue
        if u < neg(u):
            u = neg(u)
            b = (-b) % M
        d = gcd(*u)
        for m in range(1, d + 1):
            if d % m:
                continue
            for k in range(M):
                if (m * k - b) % M == 0:
                    out.add((tuple(x // m for x in u), k))
    return sorted(out, key=lambda v: sum(map(abs, v[0])))


def divides(A, u, b, M):
    # u is lex positive, divide by X^u - zeta^(-b) in the Laurent ring.
    P = A.copy()
    Q = {}
    table = powers(M)
    while P:
        t = max(P)
        a = P.pop(t)
        s = dv(t[:-1], u)
        if min(s) < 0:
            return None
        # Normalized so exponents nonnegative; negative coords of u allow growth in s,
        # but cancellation after long division remains necessary.
        Q[s + (t[-1],)] = a
        for j, c in table[(t[-1] - b) % M]:
            k = s + (j,)
            w = P.get(k, 0) + a * c
            if w:
                P[k] = w
            elif k in P:
                del P[k]
    # Verify the exact division by multiplication, even though the quotient
    # was obtained by ordinary leading-term cancellation.
    back = {}
    for t, w in Q.items():
        k = zv(t[:-1], u) + (t[-1],)
        back[k] = back.get(k, 0) + w
        z = t[:-1] + (t[-1] - b,)
        back[z] = back.get(z, 0) - w
    assert reduce_coeff(back, M) == A
    return normalize(Q)


def strip(A, bad, M):
    if not A or uv(A):
        return A
    width = tuple(map(max, zip(*A)))[:-1]
    for u, b in bad:
        while all(abs(x) <= w for x, w in zip(u, width)):
            B = divides(A, u, b, M)
            if not B:
                break
            A = B
            if uv(A):
                return A
            width = tuple(map(max, zip(*A)))[:-1]
    return A


# 5. Sparse integral polynomial deductions.
def reduce_axis(F):
    # Small unimodular elementary changes of variables. Subtracting a multiple of
    # the constant vector just rotates every direction by the same monomial.
    def balance(v):
        n = len(v)
        k = (sum(v) + n // 2) // n
        return tuple(j - k for j in v)

    def cost(v):
        return sum(i * i for i in v)

    B = [balance(z) for z in F]
    changed = True
    while changed:
        changed = False
        for j in range(len(B)):
            for i in range(len(B)):
                if i == j:
                    continue
                a, b = B[i], B[j]
                q = round(Fraction(dot(a, b), dot(a, a)))
                for k in [q, q + 1, q - 1]:
                    if k == 0:
                        continue
                    c = balance(sub(b, k, a))
                    if cost(c) < cost(B[j]):
                        B[j] = c
                        changed = True
    return sorted(B, key=cost, reverse=True)


def redundancy(v, F, M, h):
    P = forbid(v, F, M, h)
    W = get_equations(v, F, M, h)
    if any(uv(r) for r in W):
        return True, None, None
    W = [strip(a, P, M) for a in W]
    if any(uv(r) for r in W):
        return True, None, None
    return False, W, P


def rankorder(z):
    return (sum(z[:-1]), z)


def gb(W, P, M, limit=120, cut=380):
    # Search limits can only make this procedure FAIL to certify. Success
    # always requires an explicit contradiction through uv().
    # Laurent monomials indexed by free parameters followed by root-of-unity exponent.
    # Every produced equation is a necessary condition, only a monomial is terminal.
    dim = len(cyclo(M)) - 1
    ag = rankorder
    heap = []
    serial = 0

    def enqueue(g):
        nonlocal serial
        if not g:
            return
        x = max(g, key=ag)
        heapq.heappush(heap, (ag(x), len(g), serial, x, g))
        serial += 1

    def shift(g, b):
        return normalize(
            reduce_coeff({x[:-1] + (x[-1] + b,): v for x, v in g.items()}, M)
        )

    def put(g):
        if not g:
            return
        for i in range(dim):
            enqueue(g if not i else shift(g, i))

    def sp(a, x, b, y):
        # Cancel leading terms. Can shift any free coordinate by any integer.
        t = dv(x, y)
        u = {k: v * b[y] for k, v in a.items()}
        for k, v in b.items():
            j = zv(t, k)
            u[j] = u.get(j, 0) - v * a[x]
        return normalize(reduce_coeff(u, M))

    for w in W:
        put(w)
    R = []
    n = 0
    steps = 0
    while heap and n < limit and steps < 2000:
        _, _, _, x, g = heapq.heappop(heap)
        if uv(g):
            return True, n
        steps += 1
        existing = next(
            (
                (z, k)
                for z, k in R
                if x[-1] == z[-1] and all(s >= t for s, t in zip(x, z))
            ),
            None,
        )
        if existing:
            z, k = existing
            f = sp(g, x, k, z)
            if not f:
                continue
            if len(f) > cut or any(abs(j).bit_length() > 1200 for j in f.values()):
                continue
            if len(f) <= 20:
                f = strip(f, P, M)
            enqueue(f)
            continue
        if any(g == k for z, k in R):
            continue
        n += 1
        for z, k in R:
            if z[-1] != x[-1]:
                continue
            if all(s * t == 0 for s, t in zip(x[:-1], z[:-1])) and dim == 1:
                continue
            f = sp(g, x, k, z)
            if not f:
                continue
            if len(f) <= 15:
                f = strip(f, P, M)
            if len(f) < cut:
                enqueue(f)
        R.insert(0, (x, g))
        if dim > 1:
            for j in range(1, dim):
                enqueue(shift(g, j))
    return False, n


# 6. Optional elimination by a linear equation.
def addpoly(A, B):
    C = A.copy()
    for a, b in B.items():
        q = C.get(a, 0) + b
        if q:
            C[a] = q
        elif a in C:
            del C[a]
    return C


def mulpoly(A, B, M):
    C = {}
    for a, b in A.items():
        for x, y in B.items():
            z = zv(a, x)
            C[z] = C.get(z, 0) + b * y
    return reduce_coeff(C, M)


def cost(w):
    return sum(tuple(map(max, zip(*w)))[:-1]), len(w)


# Eliminate coordinate X_k. If a+bX_k=0, then any equation f(X_k)=0
# of degree d implies sum f_j (-a)^j b^(d-j)=0, without dividing by b.
# This uses only polynomial consequences, even when a=b=0. A cost
# threshold can skip a candidate consequence, never certify success.
def project(W, P, M, k):
    def coeff(A):
        c = [{} for _ in range(max(z[k] for z in A) + 1)]
        for z, v in A.items():
            c[z[k]][z[:k] + (0,) + z[k + 1 :]] = v
        return c

    B = list(map(coeff, W))
    L = [x for x in B if len(x) == 2]
    R = [x[0] for x in B if len(x) == 1]
    D = [(u, b) for u, b in P if u[k] == 0]
    if L:
        L.sort(key=lambda a: sum(map(len, a)))
        for i, (a, b) in enumerate(L):
            x = {j: -c for j, c in a.items()}
            for f in B if i == 0 else L[i + 1 :]:
                if len(f) <= 1 or f == [a, b] or len(f) > 6:
                    continue
                r = f[-1]
                y = b
                for j, g in enumerate(f[-2::-1]):
                    if len(r) * len(x) + len(y) * len(g) > 5000:
                        break
                    r = addpoly(mulpoly(r, x, M), mulpoly(g, y, M))
                    if j + 2 < len(f):
                        y = mulpoly(y, b, M)
                else:
                    if not r:
                        continue
                    r = strip(normalize(r), D, M)
                    if uv(r):
                        return [r], D
                    if r not in R:
                        R.append(r)
    return sorted(R, key=cost), D


def eliminate(W, P, M, axes):
    if not W:
        return False
    for k in sorted(axes, key=lambda k: sum(max(x[k] for x in w) for w in W)):
        if not any(max(x[k] for x in w) == 1 for w in W):
            continue
        B, D = project(W[:18], P, M, k)
        if not B:
            continue
        if uv(B[0]):
            return True
        if len(B) < 2:
            continue
        if len(axes) > 2 and eliminate(B, D, M, axes - {k}):
            return True
        if len(B) >= 2 and gb(B[:18], D, M, limit=30, cut=150)[0]:
            return True
    return False


# 7. Exhaustion. Test all surviving roots of unity. When a quick test
# fails try elimination, then different orders of the free coordinates.
def certify(v, F, M, h):
    g = gcd(*h, M)
    h = tuple(a // g for a in h)
    M = M // g
    if M == 1:
        M = 2  # the exponents h are then all zero
    if not F:
        return any(uv(r) for r in get_equations(v, F, M, h))
    F = reduce_axis(F)
    ok, W, P = redundancy(v, F, M, h)
    if ok or gb(W, P, M, limit=22)[0]:
        return True
    if eliminate(sorted(W, key=cost), P, M, set(range(len(F)))):
        return True
    if len(F) >= 2:
        G = F.copy()
        G[0] = sub(F[0], -1, F[1])
        ok, W, P = redundancy(v, G, M, h)
        if ok or eliminate(sorted(W, key=cost), P, M, set(range(len(F)))):
            return True
    # All changes below are invertible renamings of the nonzero parameters.
    for order in pm(F):
        for signs in product((1, -1), repeat=len(F)):
            free = [row if s == 1 else neg(row) for row, s in zip(order, signs)]
            ok, W, P = redundancy(v, free, M, h)
            if ok or gb(W, P, M)[0]:
                return True
    return False


def main():
    import sys

    if len(sys.argv) == 1:
        part, parts = 0, 1
    elif len(sys.argv) == 3:
        part, parts = map(int, sys.argv[1:])
    else:
        raise SystemExit("Usage: python3 sixpoint.py [residue modulus]")
    assert 0 <= part < parts
    choices = five()
    total = 0
    for name, gen, expect in [
        ("Adjacent", adjacent, (4889, [15602, 6902, 522, 5])),
        ("Disjoint", disjoint, (4117, [16257, 5841, 504, 5])),
    ]:
        cases = gen(choices)
        counts = Counter()
        active = unresolved = 0
        for i, v in enumerate(cases):
            if i % parts != part:
                continue
            live = False
            for k, (F, M, h) in enumerate(solutions(v)):
                live = True
                if not certify(v, F, M, h):
                    print("Unresolved", name, i, k, v, F, M, h, flush=True)
                    unresolved += 1
                counts[len(F)] += 1
            active += int(live)
            if (i // parts) % 500 == 0:
                print("Progress", name, i, active, counts, flush=True)
        print(name, "part", part, "of", parts, "active orbits", active, flush=True)
        print(
            "Excluded branches by dimension:", dict(sorted(counts.items())), flush=True
        )
        assert not unresolved
        if parts == 1:
            assert sorted(counts) == [1, 2, 3, 4]
            assert (active, [counts[t] for t in range(1, 5)]) == expect
        total += sum(counts.values())
    print("PASS:", total, "branches in the requested range.")


if __name__ == "__main__":
    main()
