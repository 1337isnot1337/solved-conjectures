# Abel mean of D: Q(s) = F(e^-s)^2 + F(e^-2s) - 2/(1-e^-s) = 2(1-e^-s) sum_x D(x) e^-sx, F includes a_0=0
import sys, numpy as np, math
a = np.fromfile(sys.argv[1], dtype=np.uint64).astype(np.float64)
amax = a[-1]
print("X(=1/s)    meanD_Abel   meanD/X^0.25   meanD/X^0.5  meanD/X  local_slope")
prev=None
for e in np.arange(3, math.log10(amax/40)+1e-9, 0.5):
    X = 10**e; s = 1.0/X
    F1 = 1.0 + np.sum(np.exp(-s*a)); F2 = 1.0 + np.sum(np.exp(-2*s*a))
    Q = F1*F1 + F2 - 2.0/(-math.expm1(-s))
    m = Q/(2*math.exp(-s))
    sl = '' if prev is None else f"{(math.log(m)-math.log(prev))/(0.5*math.log(10)):.3f}"
    prev = m
    print(f"1e{e:4.1f}  {m:12.4g}  {m/X**0.25:10.3g}  {m/X**0.5:10.3g}  {m/X:9.3g}  {sl}")
