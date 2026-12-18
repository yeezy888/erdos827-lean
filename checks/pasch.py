#!/usr/bin/env python3
"""Dyadic enclosure certificate for the Pasch family, Appendix C.
Zi Ye and Weiqi Tao. MIT license. AI use is described in the README.
Every ball represents [(m-r)/S, (m+r)/S]. No floating point arithmetic.
Coefficients are stored in ascending order, including formal leading terms.
"""

from itertools import combinations as cb, product
from math import isqrt, factorial, comb
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable Python assertions.")
NBIT = 640
S = 1 << NBIT


class Ball:
    __slots__ = ("m", "r")

    def __init__(self, m, r=0):
        self.m = m
        self.r = r

    def __add__(self, b):
        if type(b) == int:
            return Ball(self.m + b * S, self.r)
        return Ball(self.m + b.m, self.r + b.r)

    __radd__ = __add__

    def __sub__(self, b):
        if type(b) == int:
            return Ball(self.m - b * S, self.r)
        return Ball(self.m - b.m, self.r + b.r)

    def __rsub__(self, b):
        return -self + b

    def __neg__(self):
        return Ball(-self.m, self.r)

    def __mul__(self, b):
        if type(b) == int:
            return Ball(self.m * b, self.r * abs(b))
        x, y, r, s = self.m, b.m, self.r, b.r
        return Ball((x * y) >> NBIT, ((abs(x) * s + abs(y) * r + r * s) >> NBIT) + 2)

    __rmul__ = __mul__

    def __truediv__(self, b):
        if type(b) == int:
            b = Ball(b * S)
        y = b.m
        if abs(y) <= b.r:
            raise ZeroDivisionError
        # The integer residual |m*S-z*y| is less than |y|.
        z = (self.m << NBIT) // y
        return Ball(z, ((self.r * S + abs(z) * b.r + abs(y)) // (abs(y) - b.r)) + 1)

    def __rtruediv__(self, b):
        return Ball(b * S) / self

    def sqrt(self):
        assert self.m >= self.r
        a = isqrt((self.m - self.r) * S)
        b = isqrt((self.m + self.r) * S) + 1
        return Ball((a + b) // 2, (b - a + 1) // 2)

    def __pow__(self, k):
        assert k >= 0
        if not k:
            return Ball(S)
        if k == 1:
            return self
        t = self ** (k // 2)
        return t * t if k % 2 == 0 else t * t * self

    def sign(self):
        if self.m > self.r:
            return 1
        if self.m < -self.r:
            return -1
        return 0


def labels(seq):
    A = [Ball(S * a) / b for a, b in seq]
    v = [a * a for a in A]
    u = [(a - 1 / a) / (a + 1 / a) for a in v]
    C = (v[0] + 1 / v[0]) * (v[1] + 1 / v[1]) * (v[2] + 1 / v[2]) / 8
    k = [u[i - 1] * u[i - 2] / u[i] for i in range(3)]

    def residual(h):
        # h minus the product of the three squared centre parameters.
        g = 1 / h
        z = [C * ((h - g) + (h + g) * q) / 2 for q in k]
        b = [(t * t + 1).sqrt() - t for t in z]
        return (h - b[0] * b[1] * b[2]).sign(), b

    lo, hi = S // 1024, S * 2
    assert residual(Ball(lo))[0] == -1 and residual(Ball(hi))[0] == 1
    while hi - lo > 2:
        m = (hi + lo) // 2
        sig = residual(Ball(m))[0]
        if not sig:
            break
        if sig == 1:
            hi = m
        else:
            lo = m
    assert (hi - lo).bit_length() < 50
    s = residual(Ball((hi + lo) // 2, (hi - lo + 1) // 2))[1]
    return [b for a, t in zip(A, s) for b in (t.sqrt() * a, t.sqrt() / a)]


def add(A, B):
    return [a + b for a, b in zip(A, B)] + A[len(B) :] + B[len(A) :]


def mul(A, B):
    c = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            c[i + j] = c[i + j] + a * b
    return c


def sub(A, B):
    return add(A, [-b for b in B])


def scale(A, c):
    return [v * c for v in A]


def old(a, b, c):
    u, v, w = a * a, b * b, c * c
    return (1 + u * v) * (1 + u * w) * (1 + v * w) / (u * v * w)


def polys(vals, U, tilt=3):
    # At X=U+tilt*Y, generate polynomials in Y.
    B = [1 / a for a in vals]
    E = list(cb(range(4), 2))
    norms = [
        [a * a + b * b, 2 * (tilt * a + b), tilt * tilt + 1]
        for a, b in zip([U - w for w in vals], [-w for w in B])
    ]
    D = {}
    L = {}
    for i, j in E:
        x, y = vals[j] - vals[i], B[j] - B[i]
        L[i, j] = [(U - vals[i]) * y + B[i] * x, tilt * y - x]
        D[i, j] = scale(mul(norms[i], norms[j]), x * x + y * y)
    out = []
    # H: equality between edges sharing i, swap j,k
    for i in range(4):
        for j, k in cb([x for x in range(4) if x != i], 2):
            a, b = vals[i] - vals[j], B[i] - B[j]
            c, d = vals[i] - vals[k], B[i] - B[k]
            r, s = a * c - b * d, a * d + b * c
            a, b = U - vals[j], -B[j]
            c, d = U - vals[k], -B[k]
            out.append(
                [
                    r * (a * d + b * c) - s * (a * c - b * d),
                    r * (a + c + tilt * (b + d)) - s * (tilt * (a + c) - b - d),
                    2 * tilt * r - (tilt * tilt - 1) * s,
                ]
            )
    L2 = {e: mul(L[e], L[e]) for e in E}
    for e in E:
        for i in e:
            z = old(*(vals[j] for j in range(4) if j != i))
            out.append(sub(D[e], scale(L2[e], z)))
    for i in (1, 2, 3):
        e = (0, i)
        f = tuple(j for j in (1, 2, 3) if j != i)
        out.append(sub(mul(D[e], L2[f]), mul(D[f], L2[e])))
    assert len(out) == 27
    return out


def deg(a, b):
    return a * b - (8 if min(a, b) >= 4 else 0)


def modpoly(A, B):
    M = len(A) - len(B)
    a = A.copy()
    for i in range(M, -1, -1):
        h = a.pop() / B[-1]
        for j in range(len(B) - 1):
            a[i + j] = a[i + j] - h * B[j]
    return a


def resultant(A, B):
    # Euclidean recurrence. Any unresolved divisor aborts certification.
    m, n = len(A) - 1, len(B) - 1
    if m < n:
        return ((-1) ** (m * n)) * resultant(B, A)
    if n == 0:
        return B[0] ** m
    c = modpoly(A, B)
    return ((-1) ** (m * n)) * B[-1] ** (m - n + 1) * resultant(B, c)


def coprime(A, B):
    try:
        if len(A) < len(B):
            A, B = B, A
        while len(B) > 1:
            A, B = B, modpoly(A, B)
        return bool(B[0].sign())
    except ZeroDivisionError:
        return False


@lru_cache(None)
def transform(d):
    # polynomial at points z=0,...,d to ascending coefficients, multiplied by d!
    T = [[0] * (d + 1) for _ in range(d + 1)]
    t = [1]
    for i in range(d + 1):
        for j in range(i + 1):
            w = (-1) ** (i - j) * comb(i, j) * factorial(d) // factorial(i)
            for k, c in enumerate(t):
                T[k][j] += c * w
        t = mul(t, [-i, 1])
    return T


def interp(samples):
    return [
        sum((a * b for a, b in zip(row, samples) if a), Ball(0))
        for row in transform(len(samples) - 1)
    ]


def plane(v, labels, tilt):
    co = [labels[abs(i) - 1] * (1 if i > 0 else -1) for i in v]
    return list(
        zip(*(polys(co, Ball(S * (8 * j - 113) // 64), tilt) for j in range(29)))
    )


def projected(A, B):
    m, n = len(A[0]) - 1, len(B[0]) - 1
    l = deg(m, n)
    y = [resultant(a, b) for a, b in zip(A[: l + 1], B[: l + 1])]
    return interp(y)


def verify():
    parts = ((1, 2, 3, 4), (-1, -2, 5, 6), (-3, -4, -5, -6))
    seq = ((7, 5), (3, 2), (7, 4))
    X = labels(seq)
    assert all(x.sign() == 1 for x in X)
    assert all((x - y).sign() for x, y in cb(X, 2))
    for ids in cb(range(12), 4):
        a, b, c, d = (X[i // 2] for i in ids)
        assert (a * b * c * d - 1).sign()
    Z = [plane(v, X, 3) for v in parts]
    count, full = 0, 0
    for i, A in enumerate(Z[0]):
        tables = []
        for face in Z[1:]:
            row = []
            for j, B in enumerate(face):
                p = projected(A, B)
                assert p[-1].sign(), ("uncertain degree", i, j)
                full += 1
                row.append(p)
            tables.append(row)
        for j, B in enumerate(tables[0]):
            for k, C in enumerate(tables[1]):
                assert coprime(B, C), ("uncertain gcd", i, j, k)
                count += 1
    assert count == 27**3 and full == 2 * 27**2
    print("Dyadic scale 2^%d, ratios 7/5, 3/2, 7/4." % NBIT)
    print("Full degrees certified:", full)
    print("Coprime pairs certified:", count)
    print("PASS: all iterated resultants are nonzero at the test parameter.")


if __name__ == "__main__":
    verify()
