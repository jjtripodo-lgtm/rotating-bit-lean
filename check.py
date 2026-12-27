"""Independent checks for WhatMemoryReveals.tex. No network or random inputs."""
import hashlib
import json
import re
from decimal import Decimal as D, getcontext
from itertools import combinations
from math import comb
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

getcontext().prec = 55
ROOT = Path(__file__).resolve().parent


def check_receipt():
    from verify import sources
    sources()


def positive_shift(n, lo, hi, num, den):
    # Positive definite iff every leading principal minor of num I - den A
    # is positive. A is the normalized tridiagonal adjacency on layers.
    u, w = 1, num
    if w <= 0:
        return False
    for j in range(lo, hi):
        u, w = w, num * w - den * den * (j + 1) * (n - j) * u
        if w <= 0:
            return False
    return True


def log2(x):
    return x.ln() / D(2).ln()


def exact_rows():
    rows = [(9, 0, 1, "1.5850", "0.3333"), (16, 0, 2, "1.2382", "0.4239"),
            (23, 1, 3, "1.1528", "0.4497"),
            (32, 0, 4, "1.0365", "0.4875"), (64, 0, 7, "1.0035", "0.4988"),
            (100, 0, 11, "0.9238", "0.5271"), (256, 0, 29, "0.7946", "0.5765")]
    den = 10**20
    count = 0
    for n, low, k, leak, visibility in rows:
        budget = 2 ** (n // 2) - 1
        assert sum(comb(n, j) for j in range(low, k + 1)) <= budget
        bottom, top = 0, (n + 1) * den
        while top - bottom > 1:
            mid = (bottom + top) // 2
            if positive_shift(n, low, k, mid, den):
                top = mid
            else:
                bottom = mid
        assert not positive_shift(n, low, k, bottom, den)
        for a in range((n + 1) // 2):
            size = 0
            for b in range(a, (n + 1) // 2):
                size += comb(n, b)
                if size > budget:
                    break
                count += 1
                assert positive_shift(n, a, b, top, den)
                if (a, b) != (low, k):
                    assert positive_shift(n, a, b, bottom, den)
        for end in (bottom, top):
            v = D(end) / (den * n)
            assert format(v, ".4f") == visibility
            assert format(-log2(v), ".4f") == leak
        print("axes", n, "layers", (low, k), "bits", leak, "private visibility", visibility)
    assert count == 613
    assert sum(comb(23, j) for j in range(4)) == 2048
    assert 2 * 22 + 3 * 21 == 107 and 23 + 2 * 22 == 67
    assert [n for n in range(3, 501) if n + 1 >= 2**(n // 2)] == [3, 4, 5, 7]
    print("Affordable layer intervals checked by integer minors:", count)
    assert comb(101, 11) <= 2**50 - 1 < comb(101, 12)
    for n in range(3, 501):
        for j in range((n + 3) // 4, (n + 1) // 2):
            assert comb(n, j) >= 2**(n // 2)
        if n % 2 == 0 and n >= 6:
            assert comb(n, n // 2) // 2 >= 2**(n // 2)
    assert comb(4, 2) // 2 == 3


def limits():
    a, b = D(0), D("0.5")
    for _ in range(145):
        t = (a + b) / 2
        if -t * log2(t) - (1 - t) * log2(1 - t) < D("0.5"):
            a = t
        else:
            b = t
    v = 2 * (t * (1 - t)).sqrt()
    assert str(-log2(v)).startswith("0.6761135459")
    assert str(v).startswith("0.6258489705")
    assert str((1 - v) / 2).startswith("0.1870755147")
    print("Dimension limit (decimal):", *[format(x, ".12f") for x in (t, v, -log2(v))])


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-11, rtol=2e-11)


def indices(n, layers):
    return [s for j in layers for s in combinations(range(n), j)]


def wedge(g, basis):
    # Exterior power action as minors, independent of the edge construction.
    u = np.zeros((len(basis), len(basis)))
    for j, s in enumerate(basis):
        for k, t in enumerate(basis):
            if len(s) == len(t):
                u[j, k] = np.linalg.det(g[np.ix_(s, t)]) if s else 1
    return u


def rotation(n):
    g = np.eye(n)
    for i in list(range(n - 1)) + list(range(n - 2, -1, -1)):
        g[[i, i + 1]] = np.array([[.6, -.8], [.8, .6]]) @ g[[i, i + 1]]
    return g


def exterior():
    total = 0
    for n, layers in [(9, [0, 1]), (6, [1, 2, 3]), (7, [0, 1, 3, 4])]:
        # Some controls deliberately test the converse outside the small-size regime.
        basis = indices(n, layers)
        N = len(basis)
        loc = {s: j for j, s in enumerate(basis)}
        C = np.zeros((n, N, N))
        for i in range(n):
            for j, s in enumerate(basis):
                t = tuple(sorted(set(s) ^ {i}))
                if t in loc:
                    C[i, j, loc[t]] = (-1) ** sum(x < i for x in s)
            assert np.linalg.norm(C[i], 2) < 1 + 1e-12
        g = rotation(n)
        u = wedge(g, basis)
        close(u.T @ u, np.eye(N))
        for j in range(n):
            close(u.T @ C[j] @ u, np.einsum("i,ist->st", g[j], C))
        # Deliberately nonsymmetric input distributions.
        p = np.array([1 + (np.arange(N) * (i + 1) + i) % 11 for i in range(n)])
        p = p / p.sum(axis=1)[:, None]
        amp = np.sqrt(p)
        aff = np.einsum("ij,ijk,ik->i", amp, abs(C), amp)
        v = 0.91 * min(aff)
        assert 0 < v < 1
        for i in range(n):
            mean = np.diag(p[i])
            corr = C[i] * np.outer(amp[i], amp[i]) * (v / aff[i])
            b = sum(p[i, j] for j, s in enumerate(basis) if i in s)
            assert v * v <= 4 * b * (1 - b) + 1e-13
            for sign in (1, -1):
                rho = mean + sign * corr
                assert np.linalg.eigvalsh(rho).min() >= -1e-12
                close(np.trace(rho), 1)
                close(np.einsum("ijk,kj->i", C, u @ rho @ u.T), sign * v * g[:, i])
                total += n
    print("Exterior-power signed detector means (floating point):", total)


def spin():
    X = np.array([[0, 1], [1, 0]])
    Y = np.array([[0, -1j], [1j, 0]])
    Z = np.diag([1, -1])
    total = 0
    for n in range(3, 11):
        r = n // 2
        d = 2**r
        C = []
        for i in range(n):
            mat = np.ones((1, 1), complex)
            for k in range(r):
                op = Z if k < i // 2 else ([X, Y][i % 2] if k == i // 2 else np.eye(2))
                mat = np.kron(mat, op)
            assert np.trace(mat) == 0
            C.append(mat)
        for i in range(n):
            for j in range(n):
                assert np.array_equal(C[i] @ C[j] + C[j] @ C[i], 2 * (i == j) * np.eye(d))
                total += 1
        U = np.eye(d)
        for i in list(range(n - 1)) + list(range(n - 2, -1, -1)):
            U = ((2 * np.eye(d) + C[i + 1] @ C[i]) / np.sqrt(5)) @ U
        close(U.conj().T @ U, np.eye(d))
        g = rotation(n)
        for i in range(n):
            close(U @ C[i] @ U.conj().T, sum(g[j, i] * C[j] for j in range(n)))
    print("Clifford generator pairs checked:", total)


if __name__ == "__main__":
    check_receipt()
    exact_rows()
    limits()
    exterior()
    spin()
