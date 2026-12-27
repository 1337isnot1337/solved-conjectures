"""Check of Lemma 2(3) and of the final bound in PROOF.md of the IT/IE/IN example.

For random finite N the number of restrictions of T to N is counted over a full
period range of theta and compared with k*m^2.  Also t^o is found in theta.
"""
import random
def v(n):
    e = 0
    while n % 2 == 0: n //= 2; e += 1
    return e
rng = random.Random(3)
Q = 1 << 15
for k in (3, 4, 5):
    th = [None] + [v(n) % k for n in range(1, Q + 8200)]
    worst = 0
    for _ in range(12):
        m = rng.randrange(2, 13)
        N = rng.sample(range(rng.choice([16, 64, 1024, 4096])), m) if rng.random() < .7 else [rng.choice([1, 3]) << j for j in range(min(m, 11))]
        N = sorted(set(N)); m = len(N)
        c = len({tuple(th[q + n] for n in N) for q in range(1, Q)})
        assert c <= k * m * m, (k, N, c)
        worst = max(worst, c / (k * m * m))
    R = 20
    for o in range(k):
        M = next(M for M in range(6, 15) if M % k == o)
        assert [th[2**M + n] for n in range(-R, R + 1)] == [(o if n == 0 else v(abs(n)) % k) for n in range(-R, R + 1)]
    print("k", k, "largest ratio to k m^2:", round(worst, 3))
