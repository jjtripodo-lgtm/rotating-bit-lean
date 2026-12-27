"""Check the written score identity, including singular midpoints and complex Kraus operators."""
import numpy as np
rng = np.random.default_rng(112358)
def matrix(n, m):
    return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
def adj(a):
    return a.conj().T
def contraction(n):
    u = np.linalg.qr(matrix(n,n))[0]
    return (u*rng.uniform(-1,1,n))@adj(u)
count = 0
for n in range(2,9):
    for rank in range(1,n+1):
        q = np.linalg.qr(matrix(n,rank))[0]
        weights = np.arange(1,rank+1,dtype=float)
        weights /= weights.sum()
        root = (q*np.sqrt(weights))@adj(q)
        tau = root@root
        inv = (q/np.sqrt(weights))@adj(q)
        for branches in [1,2,5]:
            k = np.linalg.qr(matrix(n*branches,n))[0].reshape(branches,n,n)
            u = k@root
            np.testing.assert_allclose(np.vdot(u,u),1,atol=2e-13,rtol=0)
            for _ in range(4):
                b = contraction(n)
                r = contraction(n)
                r = (r-np.trace(tau@r).real*np.eye(n))/2
                plus,minus = tau+root@r@root, tau-root@r@root
                for rho in (plus,minus):
                    assert np.linalg.eigvalsh(rho).min() >= -2e-13
                    assert abs(np.trace(rho)-1)<2e-13
                ref = inv@(plus-minus)@inv/2
                score = np.vdot(u,b@u@ref)
                target = sum(np.trace(b@a@(plus-minus)@adj(a))/2 for a in k)
                assert abs(score-target)<2e-13 and abs(score.imag)<2e-13
                count += 1
assert count == 420
print('Passed',count,'matrix score comparisons.')
