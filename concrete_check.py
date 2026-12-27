"""Numerical regression for SO(n) stabilizers, word order and noisy block costs."""
import numpy as np

rng = np.random.default_rng(20261226)

def orth(d, sign):
    q, _ = np.linalg.qr(rng.normal(size=(d,d)))
    if np.linalg.det(q)*sign < 0:
        q[:,0] *= -1
    return q

def mirror(v):
    u = v / np.linalg.norm(v)
    return np.eye(len(v))-2*np.outer(u,u)

def same(x,y):
    np.testing.assert_allclose(x,y,rtol=0,atol=2e-10)

for n in range(3,17):
    I = np.eye(n)
    p = I.copy()
    p[:2,:2] *= -1
    for sign in (1,-1):
        for _ in range(10):
            y = np.zeros_like(I)
            y[:2,:2] = orth(2,sign)
            y[2:,2:] = orth(n-2,sign)
            original = y.copy()
            coords = rng.permutation(n)
            for i in coords:
                v = y[:,i]-I[:,i]
                if np.linalg.norm(v) < 1e-10:
                    continue
                same(p @ v,p[i,i]*v)
                r = mirror(v)
                same(p @ r,r @ p)
                y = r @ y
                same(y[:,i],I[:,i])
            same(y,I)
            letters = [original,orth(n,1),orth(n,1)]
            w = rng.integers(0,3,30)
            forward, pulled = I.copy(), I.copy()
            for k in w:
                forward = letters[k].T @ forward
                pulled = pulled @ letters[k]
            same(forward,pulled.T)
print('Checked 280 stabilizers and reversed words')

slow = fast = 0
for C in [1,2,5,11]:
    B = 40*C
    for b in range(6,207):
        for T in sorted({B*b,max(B*b,2*C*b*b-1),max(B*b,2*C*b*b)}):
            if 2*C*b*b <= T:
                fast += 1
                continue
            slow += 1
            # Worst allowed block mass, with a mix of concentrated and diffuse hits.
            I = T//B
            weights = rng.exponential(size=b)**3
            hits = rng.multinomial(I,weights/weights.sum())
            for d in range(1,b//2+1):
                h = int(np.min(hits[:-d]+hits[d:]))
                if not (B*(b-d)*h <= 2*T and h < b and
                        2*C*(I+(h+1)**2+b+6) <= T):
                    raise AssertionError((C,B,b,T,d,h))
print('Direct cases',fast,'Window cases',slow)
