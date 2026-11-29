import sys, time
sys.path.insert(0, '.')
from p409_nt import is_prime, sigma
LIM = int(sys.argv[1]); MAXSTEP = 200; MAXVAL = 10**40
worst = []
unresolved = []
t0 = time.time()
for n in range(2, LIM + 1):
    m, k = n, 0
    while not is_prime(m):
        m = sigma(m) - 1
        k += 1
        if k > MAXSTEP or m > MAXVAL:
            unresolved.append((n, k, m)); break
    else:
        worst.append((k, n, m))
worst.sort(reverse=True)
print('time', round(time.time() - t0, 1), 's; n<=', LIM)
print('top step counts (steps, n, prime reached digits):', [(k, n, len(str(m))) for k, n, m in worst[:12]])
print('unresolved within limits:', len(unresolved), unresolved[:10])
