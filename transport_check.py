"""Exact small-chain cross-checks. Python standard library only."""
from itertools import product


def step(x, i):
    a, b = x[i:i+2]
    y = [5*v for v in x]
    y[i:i+2] = 3*a-4*b, 4*a+3*b
    return tuple(y)


def arrive(k, tmax):
    # Forward chronological cone pruning. A gate on two zeros can be dropped.
    states = {(1,)+(0,)*(k-1)}
    for t in range(tmax+1):
        if any(2*abs(x[-1]) >= 5**t for x in states):
            return t
        states = {step(x, i) for x in states for i in range(k-1)
                  if (x[i] or x[i+1]) and
                  any(x[max(0, k-1-(tmax-t)):])}
    return None


def verify(word, n, m, p, q):
    a = b = (1,)+(0,)*(n-1)
    # Coordinates here are zero-based. Track twice the midpoint numerator.
    def frame():
        c = tuple(x+y for x, y in zip(a, b))
        left = sum(x*x for x in c[:p])
        r = 4*sum(x*x for x in a)-sum(x*x for x in c[:q])
        assert r >= sum((x-y)**2 for x, y in zip(a, b))
        return left, c[p:q], r
    l, x, r = frame()
    for i in word:
        a = step(a, i)
        b = step(b, i) if i+1 < m else tuple(5*v for v in b)
        ll, xx, rr = frame()
        if i == p-1:
            assert ll+xx[0]**2 == 25*(l+x[0]**2) and rr == 25*r
        elif i == q-1:
            assert rr+xx[-1]**2 == 25*(r+x[-1]**2) and ll == 25*l
        else:
            assert ll == 25*l and rr == 25*r
            assert xx == (step(x, i-p) if p <= i < q-1 else tuple(5*v for v in x))
        l, x, r = ll, xx, rr
    return a != b


if __name__ == "__main__":
    first = [arrive(k, 9) for k in range(1, 11)]
    assert first == [0, 1, 2, 3, 6, 7, 9, None, None, None]
    print("First times through T=9", first)
    print("R(0)..R(9)", [max(i for i, t in enumerate(first, 1)
                              if t is not None and t <= j) for j in range(10)])
    count = gaps = 0
    for w in product(range(4), repeat=6):
        for p, q in [(1, 2), (1, 3), (2, 3)]:
            gaps += verify(w, 5, 4, p, q)
            count += 1
    assert (count, gaps) == (12288, 462)
    print("Trajectory windows", count, "with disagreement", gaps)
