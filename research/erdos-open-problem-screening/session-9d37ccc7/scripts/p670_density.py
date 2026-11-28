# Distance-density barrier for Erdos #670: for a probability measure mu (diameter normalised to 1),
# f_mu = density of |X-Y|, X,Y iid mu.  Any n-point set with 1-separated distances and diameter L
# whose empirical measure tends to mu forces L >= (n^2/2) * esssup f_mu (1+o(1)).
import numpy as np
rng = np.random.default_rng(1)
M = 4_000_000
def maxdens(X, Y, bins=400):
    d = np.linalg.norm(X - Y, axis=1)
    D = d.max()
    h, e = np.histogram(d / D, bins=bins, range=(0, 1), density=True)
    # smooth a little to reduce MC noise
    k = 5; hs = np.convolve(h, np.ones(k)/k, mode='same')
    return hs[k:-k].max(), e[np.argmax(hs[k:-k]) + k]
def seg(n):
    t = rng.random(n); return np.c_[t, 0*t]
def disk(n):
    r = np.sqrt(rng.random(n)) / 2; th = 2*np.pi*rng.random(n); return np.c_[r*np.cos(th), r*np.sin(th)]
def arc(phi):
    def f(n):
        th = phi * rng.random(n); return np.c_[np.cos(th), np.sin(th)]
    return f
def lshape(n):
    t = rng.random(n); s = rng.random(n) < 0.5
    return np.where(s[:, None], np.c_[t, 0*t], np.c_[0*t, t])
for name, gen in [('segment', seg), ('disk', disk), ('arc pi/2', arc(np.pi/2)), ('semicircle', arc(np.pi)),
                  ('arc 0.8pi', arc(0.8*np.pi)), ('L-shape', lshape)]:
    m, at = maxdens(gen(M), gen(M))
    print(f'{name:12s} esssup f ~ {m:.3f} at s~{at:.2f}  => density bound L/n^2 >= {m/2:.3f}')
print('4/pi =', 4/np.pi, ' 2/pi =', 2/np.pi)
