"""Check that no other six-speed strict example optimizes at 2/15."""
from math import lcm

SIZE = 6
INDEX = range(SIZE)


def possible_schedules(v):
    period = 15*lcm(*v)
    p = [6*period//i for i in v]
    r = [2*t//15 for t in p]

    # Every right endpoint must have a continuation, strictly beyond it.
    def clauses():
        for i in INDEX:
            for k in range(v[i]):
                choices = []
                for j in INDEX:
                    if j == i:
                        continue
                    for h in range(-1, 2*v[j]+1):
                        z = k*p[i]+r[i]-h*p[j]
                        choices.append((i, j, z+r[j], r[j]-z-1))
                yield choices

    visits = 0

    def visit(d, pending):
        nonlocal visits
        visits += 1
        for k in INDEX:
            for i in INDEX:
                for j in INDEX:
                    if d[i][j] > d[i][k]+d[k][j]:
                        d[i][j] = d[i][k]+d[k][j]
            if any(d[i][i] < 0 for i in INDEX):
                return 0
        unsolved = []
        for group in pending:
            options = []
            for i, j, a, b in group:
                if d[i][j] <= a and d[j][i] <= b:
                    break
                if d[j][i]+a >= 0 and d[i][j]+b >= 0:
                    options.append((i, j, a, b))
            else:
                if not options:
                    return 0
                unsolved.append(options)
        if not unsolved:
            return 1
        unsolved.sort(key=len)
        count = 0
        for i, j, a, b in unsolved[0]:
            child = [row.copy() for row in d]
            child[i][j] = min(d[i][j], a)
            child[j][i] = min(d[j][i], b)
            count += visit(child, unsolved[1:])
        return count

    initial = [[p[j] if j != 0 and i != j else 0 for j in INDEX] for i in INDEX]
    return visit(initial, list(clauses())), visits

for line in open('sum6'):
    t,g=line.strip().split(': ')
    if g=='1/7':continue
    v=tuple(map(int,t.split()))
    print(v, possible_schedules(v),flush=True)

