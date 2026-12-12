"""Optional floating-point stress test, independent of the written proof."""
import numpy as np


def check(a, b, V, groups, D, general=False):
    n = len(a)
    B = np.diag(np.r_[a, b])+V if general else np.block([[np.diag(a), V], [V.conj().T, np.diag(b)]])
    lam, basis = np.linalg.eigh(B)
    tol = 1e-7
    v = np.linalg.norm(V, 2)
    assert v < (0.5 if general else np.sqrt(3)/2)
    assert np.min(np.abs(a[:, None]-b)) >= D-1e-11
    alpha = np.sqrt(3/8)*(1-1/(2*D-1)**0.5)
    selected = np.zeros(len(lam), dtype=bool)
    blocks = []
    for left, right in groups:
        r = (right-left)/2
        c = (left+right)/2
        mask = np.abs(lam-c) <= r+0.5
        assert not np.any(mask & selected)
        selected |= mask
        assert sum(mask) == sum(np.abs(b-c) < r+0.5)
        U = basis[:n, mask]
        W = basis[n:, mask]
        beta = np.linalg.norm(U, 2)**2
        assert beta < 0.5+tol
        h = np.abs(b-c)-r
        G = np.where(h <= 1e-8, -1, 2*h-1+h*(h-2)/(r+1))
        weight = W.conj().T @ (G[:, None]*W)
        if general:
            value = np.max(np.linalg.eigvalsh(weight+U.conj().T @ U))
            assert value <= -(1-4*v*v)/(2*r+1)+tol
        else:
            value = np.max(np.linalg.eigvalsh(weight))
            assert value <= -2*(0.75-v*v)/(3+2*r)+tol
        blocks.append((beta, value))
    assert sum(selected) == len(b)
    Wfull = basis[n:, selected]
    assert np.linalg.svd(Wfull, compute_uv=False)[-1] >= alpha-tol
    return np.max(blocks, axis=0)


def sample(rng, count, general=False):
    num_groups = 0
    largest = np.array([0., -np.inf])
    for i in range(count):
        D = (1.00001, 1.125, 1.5)[i % 3]
        a, b, groups = [], [], []
        edge = 0.
        for _ in range(rng.integers(1, 9)):
            a.extend([edge]*rng.integers(1, 3))
            edge += D
            width = rng.choice([0., 0.0001, 0.1, 0.25, 2., 4., 200.])
            groups.append((edge, edge+width))
            b.extend([edge, edge+width])
            b.extend(edge+rng.random(rng.integers(0, 3))*width)
            edge += width+D
        a.append(edge)
        a, b = np.array(a), np.array(b)
        # Include complex couplings, sparse chains and singular couplings.
        shape = (len(a), len(b))
        V = rng.normal(size=shape)+1j*rng.normal(size=shape)
        if i % 4 == 0:
            V *= np.abs(a[:, None]-b) < D+0.1
        if i % 4 == 1:
            V = np.outer(V[:, 0], V[0, :])
        if i % 4 == 2:
            V = np.linalg.svd(V, full_matrices=False)
            V = V[0] @ V[2]
        V *= (np.sqrt(3)/2-1e-6)/np.linalg.norm(V, 2)
        if general:
            square = (len(a)+len(b),)*2
            V = rng.normal(size=square)+1j*rng.normal(size=square)
            V = V+V.conj().T
            if i % 3 == 0:
                # Near the boundary, shift adjacent parts towards one another.
                V += np.diag(np.r_[np.ones(len(a)), -np.ones(len(b))])*75
            V *= (0.5-1e-6)/np.linalg.norm(V, 2)
        largest = np.maximum(largest, check(a, b, V, groups, D, general))
        num_groups += len(groups)
    print(count, "block matrices and", num_groups, "intervals passed.")
    print("Largest opposite squared norm and compressed weight", largest)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    sample(np.random.default_rng(1657), 1024)
    sample(np.random.default_rng(1665), 1024, general=True)
