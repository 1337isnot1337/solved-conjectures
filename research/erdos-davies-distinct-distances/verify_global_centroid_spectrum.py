"""Numerically check the uniform multiplier gap and exceptional modes."""
import numpy as np

worst = float("inf")
for n in range(5, 257):
    theta = 2*np.pi*np.arange(n)/n
    for l in range(1, n):
        a = 2*(1-np.cos(theta))*(1+np.cos(l*theta))
        b = 2j*np.sin(theta)*np.sin(l*theta)
        M = np.column_stack([a, b]) / np.sqrt(n)
        hi, lo = np.linalg.svd(M, compute_uv=False)
        if l in (1, n-1) or 2*l == n:
            assert lo < 1e-11 and hi > 1
        else:
            assert lo > 0.5
            worst = min(worst, lo)
print(f"N = 5..256, smallest nonexceptional singular value = {worst:.6f}")
