#!/usr/bin/env python3
"""Independent integer checks for Sections 1–3.
The geometric bound of twelve simple four-sets on six labels is proved
separately, using sixpoint.py. Run on Python 3.10+ without -O.
"""

from fractions import Fraction as F
from itertools import combinations as pairs
from math import ceil, comb

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")


def graph():
    edges = list(pairs(range(6), 2))
    counts = [0] * 4
    for s in range(1 << len(edges)):
        if s.bit_count() > 12:
            continue
        deg = [0] * 6
        for k, (i, j) in enumerate(edges):
            if (s >> k) & 1:
                deg[i] += 1
                deg[j] += 1
        k = deg.count(5)
        assert k <= 3
        assert k != 3 or sorted(deg) == [3, 3, 3, 5, 5, 5]
        assert 3 * k * (k - 1) <= k * (3 * deg.count(2) + 2 * deg.count(3))
        counts[k] += 1
    assert sum(counts) == (1 << 15) - 1 - 15 - comb(15, 2)
    print("Graphs by number of universal vertices, k=0..3:", counts)


def parity():
    # For h_e=2, g_e odd and r_e neighbours, let b be the sum of their h's.
    # The spare incidence count is 2(g-r)-b and the allocated part is 2r-b.
    for g in range(1, 55, 2):
        for r in range(g + 1):
            for b in range(2 * min(r, g - r) + 1):
                assert (2 * (g - r) - b) + (2 * r - b) >= 2
    print("Parity correction verified.")


def lower(p):
    cfs = (F(1, 2) - F(p, 20), F(2, 3) - F(p, 30), F(3, 4))
    A = F(4 * p, 5) + F(3 * p * (p - 1), 60)
    assert A == F(p * (p + 15), 20)
    if p <= 9:
        c = min(x / j for j, x in enumerate(cfs, 1))
        assert c == min(F(1, 4), F(10 - p, 20))
        return A, c
    assert min(cfs) == F(10 - p, 20)
    assert A + (53 - p) * min(cfs) == F(2 * (p - 12) ** 2 + 242, 20) > 12
    return F(12), F(0)


def local():
    tested = 0
    for d in range(1, 55):
        for p in range(d):
            A, c = lower(p)
            for u in range(4):
                P = d * (A / 4 + c * (d - 1 - p)) + F(u * (54 - d), 4)
                P -= F(97 * d, 40) - F(15, 2) + 12 * u
                delta = int((d, u) == (7, 3))
                assert P >= -F(delta, 4)
                assert P + F(u, 12) >= 0
                if p <= 5:
                    assert P == F(d * (p - 2) * (p - 3), 80) + F(
                        (d - 6) * (d - 5 - u), 4
                    )
                elif p <= 9 and u == 3:
                    x, t = p - 5, d - 7
                    a = 20 - 4 * x
                    b = 5 * x * x - 27 * x + 6
                    z = 7 * (5 * x * x + x + 6) - 20
                    assert 80 * P == a * t * t + b * t + z
                    assert a > 0 and b * b - 4 * a * z < 0
                elif p >= 10 and u == 3:
                    assert P == 12 - F(7 * d, 40)
                tested += 1
    for u in range(4):
        assert F(54 * u, 4) >= -F(15, 2) + 12 * u
    print("Local inequalities verified:", tested, "triples (p,d,u).")


def count():
    n = 57
    N = comb(n, 3)
    H = 27 * comb(n, 2)
    U = 3 * N - 2 * H
    assert U == 1596
    W = 81 * N + 47 * H - F(97 * H, 10) + F(15 * N, 2) - 12 * U
    assert W == F(105 * N, 2) + F(613 * H, 10)
    assert 2 * F(373, 10) - 51 == F(118, 5)
    assert comb(n, 5) - W == F(47082, 5)
    good = ceil(comb(n, 5) - W)
    assert good == 9417 and good * 445 > comb(n, 5)
    print("Guaranteed rainbow five-sets:", good, "of", comb(n, 5))

    n = 56
    N = comb(n, 3)
    assert F(159, 2) + F(15, 2) == 87
    assert F(143, 12) - F(1, 4) == F(35, 3)
    assert 46 - F(97, 10) == F(363, 10)
    assert 2 * F(363, 10) - 49 == F(118, 5)
    assert F(363, 20) + F(35, 3) == F(1789, 60)
    excess = 87 * N + F(363, 10) * (3 * N // 2) - comb(n, 5)
    assert excess == 101178
    Umax = 2 * (int(excess * 60 // 1789) // 2)
    assert Umax == 3392 and comb(n, 2) - Umax // 4 == 692
    print(
        "If no rainbow five-set at n=56, U <= 3392 and at least 692 edges have >=26 pairs."
    )


if __name__ == "__main__":
    graph()
    parity()
    local()
    count()
