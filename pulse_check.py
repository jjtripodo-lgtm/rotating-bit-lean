"""Integer checks of pruning, denominator growth and moving boundaries."""
from itertools import product
from transport_check import step


def apply(word, x):
    for j in word:
        x = step(x, j)
    return x


def reach(mask, pair):
    return mask | pair if mask & pair else mask


def prune(n, w, a, b):
    # Zero-based edges. Input sites 0..a and output sites b+1..n-1.
    f = [(2 << a)-1]
    for j in w:
        f.append(reach(f[-1], 3 << j))
    out = (1 << n) - (2 << b)
    if not f[-1] & out:
        return None
    kept = []
    for j, prev in zip(reversed(w), reversed(f[:-1])):
        pair = 3 << j
        if (out & pair) and (prev & pair):
            kept.append(j)
        out = reach(out, pair)
    return tuple(reversed(kept))


def check_prune(n, w):
    total = 0
    cols = [tuple(int(j == i) for j in range(n)) for i in range(n-1)]
    full = [apply(w, x) for x in cols]
    for b in range(n-1):
        for a in range(b+1):
            v = prune(n, w, a, b)
            if v is None:
                assert all(not any(col[b+1:]) for col in full[:a+1])
                continue
            total += 1
            for j in range(a, b):
                assert v.index(j) < v.index(j+1)
                assert v[::-1].index(j) > v[::-1].index(j+1)
            if v != w:
                mul = 5**(len(w)-len(v))
                for x, col in zip(cols[:a+1], full[:a+1]):
                    assert tuple(t*mul for t in apply(v, x)[b+1:]) == col[b+1:]
    return total


def check_height(n, w):
    x = (1,) + (0,)*(n-1)
    h = 0
    for j in w:
        x = step(x, j)
        if all(t % 5 == 0 for t in x):
            x = tuple(t//5 for t in x)
        else:
            h += 1
        assert any(t % 5 for t in x)
    assert sum(t*t for t in x) == 25**h
    return x


def wall(w):
    # Cut indices are one-based. Test bands [2,3] and [4,5].
    l, u = 3, 5
    x = (3, 4, 0, 0, 0, 0)
    admitted = [0]*6
    internal = []
    for t, j in enumerate(w):
        if j+1 == l:
            admitted[j] = x[j]*5**(len(w)-t)
            l -= 1
        if j+1 == u:
            u -= 1
        if l < 2 or u < 4:
            return 0
        if l < j+1 < u:
            internal.append(j)
        x = step(x, j)
    y = apply(internal, tuple(admitted))
    assert y[l:u] == tuple(t*5**len(internal) for t in x[l:u])
    mass = sum(t*t for t in admitted)
    assert sum(t*t for t in x[l:]) == mass
    assert sum(t*t for t in x[l:u]) * 25**sum(j >= 1 for j in w) >= mass
    return 1


def main():
    pruned = heights = 0
    for n in range(2, 6):
        for t in range(8):
            for w in product(range(n-1), repeat=t):
                pruned += check_prune(n, w)
                check_height(n, w)
                heights += 1
    print("Chronologically connected windows", pruned)
    print("Height trajectories", heights)
    example = [int(z)-1 for z in "12132214432"]
    assert check_height(5, example) == (7071, -9620, 0, 6528, 7680)
    walls = sum(wall(w) for t in range(7) for w in product(range(5), repeat=t))
    print("Eligible moving-boundary words", walls)
    assert (pruned, walls) == (135108, 8201)


if __name__ == "__main__":
    main()
