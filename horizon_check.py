"""Finite checks for HORIZON.md. No floating point in the rotation checks."""
from fractions import Fraction as F
from itertools import product
from math import log2


def sweep(j, twice=0):
    v = [F(1)] + [F(0)] * (j - 1)
    for i in range(1, j):
        for _ in range(1 + (i == twice)):
            x, y = v[i-1:i+1]
            v[i-1:i+1] = [(3*x-4*y)/5, (4*x+3*y)/5]
    assert sum(t*t for t in v) == 1 and v[-1]
    return v


def masks(n, b, ell):
    m = b*ell
    seen = set()
    for bits in product((0, 1), repeat=m):
        sites = list(range(n))
        signs = [1]*n
        for t in range(ell):
            for i in range(b):
                if bits[t*b+i]:
                    for pos in (m+i, m+i+1):
                        signs[sites[pos % n]] *= -1
            sites = sites[b:]+sites[:b]
        assert sites[:m] == [(m+i) % n for i in range(m)]
        seen.add(tuple(signs[x] for x in sites[:m]))
        for i in range(m):
            assert i//b + bool(i % b) <= ell
    assert len(seen) == 2**m
    return len(seen)


def minor(word, n, k):
    mat = [[int(i == j) for j in range(k)] for i in range(n)]
    for i in word:
        x, y = mat[i:i+2]
        mat[i] = [F(3*a-4*b, 5) for a, b in zip(x, y)]
        mat[i+1] = [F(4*a+3*b, 5) for a, b in zip(x, y)]
    det = F(1)
    for i in range(k):
        pivot = mat[i][i]
        assert pivot
        det *= pivot
        for j in range(i+1, k):
            mat[j] = [x-y*F(mat[j][i], pivot)
                      for x, y in zip(mat[j], mat[i])]
    scaled = det * 5**len(word)
    assert scaled.denominator == 1 and scaled.numerator % 2


if __name__ == "__main__":
    rows = 0
    for j in range(2, 34):
        base = sweep(j)
        for i in range(1, j):
            alt = sweep(j, i)
            assert alt[:i-1] == base[:i-1] and alt[i-1] != base[i-1]
            rows += 1
    print("Triangular row differences", rows)
    print("Mask programs", sum(masks(n, b, ell) for n in range(3, 12)
                               for b in range(1, n)
                               for ell in range(1, (n-1)//b+1)))
    count = 0
    for t in range(7):
        for word in product(range(3), repeat=t):
            for k in range(1, 4):
                minor(word, 4, k)
                count += 1
    print("Principal minors", count)
    for n, a, t in product(range(3, 35), range(2, 130), range(2, 34)):
        b = min(n-1, max(1, a.bit_length()-2))
        ell = min(t//2, (n-1)//b)
        assert a < 4 or 2**b+b <= a
        assert b*ell >= min(t*log2(a)/9, n/4)
    print("Alphabet budgets", 32*128*32)
