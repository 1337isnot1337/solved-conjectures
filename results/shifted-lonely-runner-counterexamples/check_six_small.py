"""Finite part of SIX.md. Tuple lists from Blanco, Criado and Santos, Prop. 5.12."""
from math import gcd, lcm

STRICT = [
    (2, 3, 4, 5, 6, 8), (1, 2, 3, 4, 5, 6), (1, 2, 3, 4, 5, 7),
    (1, 2, 3, 4, 6, 9), (1, 2, 3, 4, 7, 9), (1, 2, 3, 4, 8, 9),
    (1, 3, 4, 5, 6, 9), (2, 3, 4, 5, 6, 9), (1, 2, 3, 4, 8, 12),
    (1, 2, 3, 4, 7, 8), (1, 2, 3, 4, 5, 12), (2, 3, 4, 5, 6, 10),
    (1, 2, 3, 4, 5, 8), (1, 2, 3, 5, 7, 8), (1, 2, 3, 4, 6, 7),
    (1, 3, 4, 5, 7, 11), (1, 2, 4, 5, 6, 7), (2, 3, 4, 5, 6, 7),
    (1, 2, 3, 4, 8, 10), (1, 2, 3, 4, 8, 11), (1, 2, 3, 4, 5, 9),
    (1, 2, 3, 4, 8, 13), (1, 3, 4, 5, 7, 8),
]
TIGHT = [
    (1, 2, 3, 4, 6, 8), (1, 2, 3, 4, 5, 10), (1, 2, 3, 5, 7, 9),
    (1, 3, 4, 5, 6, 8), (1, 2, 3, 4, 6, 12), (1, 3, 4, 5, 6, 10),
    (1, 2, 3, 4, 5, 15), (1, 2, 3, 4, 9, 12), (1, 2, 3, 4, 8, 14),
    (1, 4, 5, 6, 7, 9), (1, 2, 3, 4, 8, 15), (1, 2, 3, 4, 8, 16),
    (1, 3, 4, 5, 6, 15), (1, 4, 5, 6, 8, 10), (1, 3, 4, 5, 10, 13),
    (1, 3, 4, 5, 6, 18), (1, 3, 4, 5, 10, 15), (2, 3, 4, 5, 6, 18),
    (1, 2, 3, 4, 8, 24), (1, 3, 4, 5, 10, 20), (1, 3, 4, 5, 10, 30),
]

SIZE = 6
INDEX = range(SIZE)


def solve(v, num, den, strict):
    # Simple cycles have length at most six, so one unit of slack after
    # multiplication by six suffices for each strict difference inequality.
    period = 6*den*lcm(*v)
    p = [period//i for i in v]
    r = [num*t//den for t in p]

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
                        choices.append((i, j, z+r[j]-strict, r[j]-z-1))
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
                return None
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
                    return None
                unsolved.append(options)
        if not unsolved:
            return d[0]
        unsolved.sort(key=len)
        for i, j, a, b in unsolved[0]:
            child = [row.copy() for row in d]
            child[i][j] = min(d[i][j], a)
            child[j][i] = min(d[j][i], b)
            centers = visit(child, unsolved[1:])
            if centers is not None:
                return centers
        return None

    initial = [[p[j] if j != 0 and i != j else 0 for j in INDEX] for i in INDEX]
    centers = visit(initial, list(clauses()))
    if centers is None:
        return False, visits

    # Independently merge the intervals of the returned solution.
    # For a strict witness shorten each half-length by a third of a unit.
    arcs = []
    for i in INDEX:
        radius = 3*r[i]-strict
        for k in range(-1, v[i]+1):
            t = 3*(centers[i]+k*p[i])
            arcs.append((t-radius, t+radius))
    reach = 0
    for a, b in sorted(arcs):
        if a > reach:
            break
        reach = max(reach, b)
    if reach < 3*period:
        raise ValueError(("Bad witness", v))
    return True, visits

def main():
    if len(STRICT) != 23 or len(TIGHT) != 21 or len(set(STRICT+TIGHT)) != 44:
        raise ValueError("Check the tuple lists.")
    attained = excluded = 0
    for v in STRICT+TIGHT:
        if not (len(v) == SIZE and 0 < v[0] and tuple(sorted(set(v))) == v
                and sum(v) <= 90 and gcd(*v) == 1):
            raise ValueError(("Bad tuple", v))
        found, steps = solve(v, 1, 7, v in STRICT)
        if not found:
            raise ValueError(("No witness", v))
        attained += steps
        if v in STRICT and v != (2, 3, 4, 5, 6, 8):
            found, steps = solve(v, 2, 15, False)
            if found:
                raise ValueError(("Possible second minimum", v))
            excluded += steps
    print(f"23 strict and 21 weak witnesses at 1/7. Nodes: {attained}.")
    print(f"22 empty trees at 2/15. Nodes: {excluded}.")


if __name__ == "__main__":
    main()
