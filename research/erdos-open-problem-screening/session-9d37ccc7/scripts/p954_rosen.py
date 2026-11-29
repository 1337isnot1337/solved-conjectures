import numpy as np, sys, time
X = int(float(sys.argv[1]))
r = np.zeros(X + 2, dtype=np.uint8)   # r[t] = # pairs (i<=j, j>=1) with a_i + a_j = t, among elements so far
A = [0, 1]
# initial pairs among {0,1}: (0,1)->1, (1,1)->2
r[1] += 1; r[2] += 1
Aarr = np.array([1], dtype=np.int64)  # elements with index >= 1
cur = 1          # last element
E_at = 0         # E(cur) = C(cur) - cur ; C(1) = 1 -> E=0
C = 1
t0 = time.time()
maxE = []        # (x, E) record of running max
runmax = -1
dy = {}          # dyadic max of E
while True:
    # scan from cur+1
    L = max(64, 6 * int(np.sqrt(cur)) + 64)
    start = cur + 1
    found = None
    Ebase = C - cur
    while found is None:
        end = min(start + L, X + 1)
        if start > X: break
        seg = r[start:end].astype(np.int64) - 1
        Es = Ebase + np.cumsum(seg)
        neg = np.nonzero(Es < 0)[0]
        if len(neg):
            idx = neg[0]
            found = start + idx
            # record E over [start, found-1]
            if idx > 0:
                m = int(Es[:idx].max()); am = int(np.argmax(Es[:idx])) + int(start)
                b = int(am).bit_length()
                if m > dy.get(b, (-1, 0))[0]: dy[b] = (m, am)
                if m > runmax: runmax = m; maxE.append((am, m))
            C = (found - 1) + Ebase + (int(Es[idx-1]) - Ebase if idx > 0 else 0)  # C(found-1)
            # C(found-1) = found-1 + E(found-1)
            C = (found - 1) + (int(Es[idx-1]) if idx > 0 else Ebase)
        else:
            m = int(Es.max()); am = int(np.argmax(Es)) + int(start)
            b = int(am).bit_length()
            if m > dy.get(b, (-1, 0))[0]: dy[b] = (m, am)
            if m > runmax: runmax = m; maxE.append((am, m))
            Ebase = int(Es[-1]); start = end
            if end > X: break
    if found is None: break
    n = found
    # C(n) before adding = C(n-1) + r[n] must be n-1 ; after adding (0,new): n
    assert C + int(r[n]) == n - 1, (n, C, int(r[n]))
    r[n] += 1
    C = n
    A.append(n)
    # new sums n + a_i for i>=1 (including itself)
    s = Aarr + n
    s = s[s <= X]
    r[s] += 1
    if 2 * n <= X: r[2 * n] += 1
    Aarr = np.append(Aarr, n)
    cur = n
    if len(A) % 5000 == 0:
        print(len(A), n, 'runmaxE', runmax, 'time', round(time.time() - t0, 1), 'maxr', int(r[:n+1].max()), flush=True)
np.save(sys.argv[2], np.array(A, dtype=np.int64))
print('terms', len(A), 'last', A[-1])
print('dyadic max E:')
for b in sorted(dy):
    m, am = dy[b]
    print(b, am, m, 'E/x^.25=%.3f E/x^.5=%.4f' % (m / am**0.25, m / am**0.5))
