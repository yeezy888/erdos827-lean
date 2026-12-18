#!/usr/bin/env python3
"""Exact checks for the small-parameter configuration. Standard library only."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")

LABELS = (-35, -131, 69, -75, 121, -71)


def Q(values):
    return (sum(values) ** 2 + sum(i * i for i in values)) // 2


def add(lines, a, b, c, support):
    """The equation a*x + b*y = c rules out this support."""
    assert a or b
    g = gcd(a, b, c)
    if a < 0 or (not a and b < 0):
        g = -g
    lines[a // g, b // g, c // g].add(support)


def max_coverage(lines):
    """Return the largest number of supports covered at a common point."""
    points = defaultdict(set)
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        det = a * e - b * d
        if det:
            key = (Fraction(c * e - b * f, det), Fraction(a * f - d * c, det))
            points[key].update(lines[a, b, c])
            points[key].update(lines[d, e, f])
    return (
        len(lines),
        len(points),
        max(map(len, lines.values())),
        max(map(len, points.values()), default=0),
    )


def bounds(labels):
    edge_sums = [sum(e) for e in combinations(labels, 2)]
    assert len(set(edge_sums)) == len(edge_sums)
    # Each key is a normalized equation a*x+b*y=c. In the regular
    # case (x,y) = (h,4*k). In the special case (x,y) = (-k,tau).
    # At infinity, the only necessary condition used is that the
    # sum of the two edge-sums be constant for all ties.
    regular = defaultdict(set)
    special = defaultdict(set)
    infinity = defaultdict(set)
    for u in combinations(labels, 4):
        assert len({Q(t) for t in combinations(u, 3)}) == 4
        for e, f in combinations(combinations(u, 2), 2):
            a, b = sum(e), sum(f)
            infinity[a + b].add(u)
            add(
                regular,
                a * a - b * b,
                a - b,
                2 * (sum(i * i for i in e) - sum(i * i for i in f)),
                u,
            )
            add(special, a - b, 0, Q(f) - Q(e), u)
        for e in combinations(u, 2):
            for t in combinations(u, 3):
                # When e is inside t, the two old choices for the
                # third point (both signs) already exhaust the circles.
                if not set(e) <= set(t):
                    add(special, sum(e), 1, Q(t) - Q(e), u)
    return (
        max_coverage(regular),
        max_coverage(special),
        max(map(len, infinity.values())),
    )


def configuration():
    p, q, r = [(a + b) // 2 for a, b in zip(LABELS[::2], LABELS[1::2])]
    x, y, z = [(a - b) // 2 for a, b in zip(LABELS[::2], LABELS[1::2])]
    assert (p, q, r, x, y, z) == (-83, -3, 25, 48, 72, 96)
    assert (
        x * (2 * p + q + r) + y * z,
        y * (p + 2 * q + r) + x * z,
        z * (p + q + 2 * r) + x * y,
    ) == (0, 0, 0)
    assert min(abs(sum(u)) for u in combinations(LABELS * 2, 4)) == 4
    print("labels", LABELS, "Jacobian", 4 * x * y * z, "minimum absolute sum", 4)


if __name__ == "__main__":
    configuration()
    print(
        "regular, special (lines, intersections, max on single line, max at intersection), infinity"
    )
    result = bounds(LABELS)
    print(result)
    assert result == ((105, 4210, 3, 10), (222, 19861, 4, 9), 6)
    print("PASS: none of the three cases can cover all 15 supports.")
