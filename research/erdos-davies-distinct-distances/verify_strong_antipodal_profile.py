"""Exact finite checks for the mean-square and matching consequences."""

from fractions import Fraction
from random import Random


def check(rng):
    q = rng.randrange(2, 24) * 2
    m = q // 2
    n = rng.randrange(2, 80)
    angles = [rng.randrange(q) for _ in range(n)]
    profile = [rng.randrange(-10, 11) for _ in range(m)]
    profile += [-x for x in profile]
    marks = [rng.randrange(-20, 21) for _ in range(n)]
    errors = [(z - profile[i])**2 for z, i in zip(marks, angles)]

    order = list(range(n))
    rng.shuffle(order)
    edges = [(p, s) for p, s in zip(order[::2], order[1::2])
             if (angles[p] - angles[s]) % q == m]
    residual = sum((marks[p] + marks[s])**2 for p, s in edges)
    # Exact antipodes cancel the profile itself; endpoints do not repeat.
    assert residual <= 2 * sum(errors)
    for p, s in edges:
        assert profile[angles[p]] + profile[angles[s]] == 0

    # Verify finite population variance decomposition within angular fibers.
    fiber_ss = Fraction(0)
    graph_ss = Fraction(0)
    for i in range(q):
        z = [v for a, v in zip(angles, marks) if a == i]
        if z:
            mean = Fraction(sum(z), len(z))
            fiber_ss += sum((v - mean)**2 for v in z)
            graph_ss += len(z) * mean**2
    assert sum(z*z for z in marks) == fiber_ss + graph_ss


if __name__ == "__main__":
    rng = Random(657)
    for _ in range(1500):
        check(rng)
    print("Verified 1500 exact marked-fiber and antipodal matching cases.")
