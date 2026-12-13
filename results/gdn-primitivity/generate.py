"""Generate excluded supergraphs. See finite.md."""
import argparse
from collections import Counter
from pathlib import Path
from time import monotonic

from pysat.solvers import Solver

from cover import candidate, extend, obstruction, outside


def enlarge(rows, t):
    n = len(rows)
    L = 3*(n-1)//2

    def reaches():
        reach = 1
        for _ in range(L):
            reach = extend(rows, reach)
        return (reach >> t) & 1

    assert not reaches()
    for i in range(n):
        for j in range(n):
            bit = 1 << j
            if rows[i] & bit:
                continue
            rows[i] |= bit
            if reaches():
                rows[i] ^= bit
    return rows


def collect(n, path):
    f, edges, target = candidate(n)
    counts = Counter()
    start = monotonic()
    print('collect', n, f.nvar, len(f.clauses), flush=True)
    with Solver(name='cadical195', bootstrap_with=f.clauses) as s, path.open('w') as out:
        while s.solve():
            model = set(s.get_model())
            t, = [i for i, v in enumerate(target) if v in model]
            rows = [sum(1 << j for j, x in enumerate(row) if x in model)
                    for row in edges]
            original = rows[:]
            reason = obstruction(enlarge(rows, t))
            if reason is None:
                print('Survivor at order', n, t, original, rows, flush=True)
                raise RuntimeError('extra obstruction needed')
            counts[reason] += 1
            print(format(sum(m << (n*i) for i, m in enumerate(rows)), 'x'), file=out)
            s.add_clause(outside(edges, rows))
            if sum(counts.values()) % 250 == 0:
                out.flush()
                print(n, counts, round(monotonic()-start, 1), flush=True)
        print('excluded', n, counts, round(monotonic()-start, 1), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('orders', type=int, nargs='+')
    for order in p.parse_args().orders:
        collect(order, Path(f'{order}.cuts'))
