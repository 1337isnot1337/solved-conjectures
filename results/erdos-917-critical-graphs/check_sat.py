"""Optional SAT check on actual graphs. Requires python-sat."""

from itertools import combinations

from pysat.solvers import Solver

from verify import graph


def test(t, m):
    vertices, edges, cross = graph(t, m)
    q = t + 3
    ids = {v: i for i, v in enumerate(sorted(vertices))}

    def var(vertex, color):
        return 1 + q * ids[vertex] + color

    cnf = []
    for v in vertices:
        choices = [var(v, c) for c in range(q)]
        cnf.append(choices)
        cnf.extend([-a, -b] for a, b in combinations(choices, 2))
    # Every q-coloring can be relabeled to agree on the palette clique.
    for c in range(q):
        cnf.append([var(('palette', c), c)])
    flags = {edge: q * len(vertices) + i for i, edge in enumerate(cross, 1)}
    for u, v in edges:
        disable = [flags[u, v]] if (u, v) in flags else []
        for c in range(q):
            cnf.append([-var(u, c), -var(v, c), *disable])
    with Solver(name='g4', bootstrap_with=cnf) as solver:
        active = [-flag for flag in flags.values()]
        assert solver.solve(assumptions=active) is False
        for i, (u, v) in enumerate(cross):
            active[i] *= -1
            assert solver.solve(assumptions=active) is True
            model = set(solver.get_model())
            assert any(var(u, c) in model and var(v, c) in model for c in range(q))
            active[i] *= -1
    print(f't={t}, m={m}: no {q}-coloring, all {len(cross)} cross-edge deletions colorable')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for t in (3, 4, 5):
        test(t, 3)
