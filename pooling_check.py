"""Enumerate the size/membership reduction on nonsymmetric finite channels."""
from math import log2, sqrt, isclose
from collections import Counter
from itertools import product
from fractions import Fraction
from random import Random

def affinity(p):
    return sum(sqrt(v * p.get((i, s ^ (1 << i)), 0)) for (i, s), v in p.items())

def divergence(p, q):
    return sum(float(v)*log2(v/q[key]) for key, v in p.items() if v)

def product_law(p, n):
    marginal = Counter()
    for (_, s), v in p.items():
        marginal[s] += v
    return {(i, s): marginal[s]/n for i, s in p}

def group(pair):
    i, s = pair
    return s.bit_count(), (s >> i) & 1

def pool(p):
    out = Counter()
    for pair, v in p.items():
        out[group(pair)] += v
    return out

def trial(n, layers, rng):
    states = [s for s in range(2**n) if s.bit_count() in layers]
    p = {}
    for i in range(n):
        weights = [rng.randrange(10) for _ in states]
        weights[0] += 1
        p.update({(i,s): Fraction(w, n*sum(weights)) for s,w in zip(states, weights)})
    q = product_law(p, n)
    x, y = pool(p), pool(q)
    sizes = Counter(map(group, p))
    lifted = {k: x[group(k)]/sizes[group(k)] for k in p}
    base = product_law(lifted, n)
    assert pool(lifted) == x and pool(base) == y
    for i in range(n):
        assert sum(lifted[i,s] for s in states) == Fraction(1,n)
    for j in layers:
        assert y[j,1] == (x[j,0]+x[j,1])*j/n
    gain = 2*sum(sqrt(x[j,0]*x[j+1,1]) for j in range(n))
    assert gain + 1e-12 >= affinity(p)
    assert isclose(gain, affinity(lifted), abs_tol=1e-12)
    assert divergence(x,y) <= divergence(p,q)+1e-12
    assert isclose(divergence(x,y), divergence(lifted,base), abs_tol=1e-12)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    rng = Random(524)
    count = 0
    for n in range(3, 10):
        for keep in product([False, True], repeat=(n+1)//2):
            if any(keep):
                trial(n, {i for i, b in enumerate(keep) if b}, rng)
                count += 1
    print("Size/membership reductions checked", count)
