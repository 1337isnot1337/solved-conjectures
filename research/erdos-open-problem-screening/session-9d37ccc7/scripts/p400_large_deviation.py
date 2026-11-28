# Large-deviation heuristic for Erdos #400 (k=2).
# For fixed typical m (iid uniform base-p digits), count a in [0,m] whose subtraction m-a has
# >= beta*L borrows (= carries of a+(m-a), = v_p(C(m,a)) by Kummer).
# Transfer matrix per digit d, state = borrow-in in {0,1}:
#   to borrow-out 0: a_i <= d - c  -> (d-c+1) choices ; to borrow-out 1: p-(d-c+1) choices
import numpy as np, math
rng = np.random.default_rng(1)
def lyap(p, z, L=200000):
    digs = rng.integers(0, p, L)
    v = np.array([1.0, 0.0]); acc = 0.0
    for d in digs:
        T = np.array([[d+1, (p-d-1)*z], [d, (p-d)*z]], dtype=float)
        v = v @ T
        s = v.sum(); acc += math.log(s); v /= s
    return acc / L
def phi(p, beta, zs):
    # log-count per digit of a with borrow fraction >= beta: inf_z (gamma(z) - beta log z), z>=1
    best = None
    for z in zs:
        g = lyap(p, z, 40000)
        val = g - beta*math.log(z)
        if best is None or val < best[0]: best = (val, z)
    return best
zs = [1.0,1.2,1.5,2,2.5,3,4,5,7,10,15,25,40,80,200,1000]
res = {}
for p in [2,3,5,7,11]:
    beta = math.log(p)/((p-1)*math.log(2))
    beta = min(beta, 1.0)
    val, z = phi(p, beta, zs)
    I = 1 - val/math.log(p)
    res[p] = I
    print(f"p={p} beta={beta:.4f} logcount/digit={val:.4f} (z*={z}) I_p={I:.4f}")
print("sum of costs at lambda=1:", sum(res.values()))
