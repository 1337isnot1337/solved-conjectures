"""Exact linear inequalities used for bounded residue supports."""

from math import gcd


def lin(*terms):
    """Sum (coefficient, column) pairs, omitting zeros."""
    out = {}
    for k, j in terms:
        out[j] = out.get(j, 0)+k
    return {j: k for j, k in out.items() if k}


def exclude(rows, cost, limit):
    """Prove cost*x >= limit for x >= 0 satisfying v*x <= h for (v,h) in rows.

    A constraint row (g,v,h) stands for g*B = h - v*N.
    B is a basic variable and N the current list of nonbasic variables.
    Both kinds are nonnegative. Initially B are slacks and N are x.
    The last row has B equal to minus the cost and is never pivoted.
    """
    def integer(v, h):
        if isinstance(h, int):
            return 1, v, h
        return 1, {i: h.denominator*c for i, c in v.items()}, h.numerator

    system = [integer(v, h) for v, h in rows]
    system.append((1, cost, 0))
    for _ in range(1000):
        g, c, h = system[-1]
        assert g > 0 and all(x >= 0 for x in c.values())
        if -h*limit.denominator >= g*limit.numerator:
            return True
        # Any basic variable with a negative constant requires a pivot.
        r = None
        for k, (a, v, b) in enumerate(system[:-1]):
            if b < 0 and (r is None or b*ag < hb*a):
                r, ag, w, hb = k, a, v, b
        if r is None:
            return False
        # Minimum ratio maintains the signs of the cost coefficients.
        j = None
        for i, u in w.items():
            if u >= 0:
                continue
            if j is None or c.get(i, 0)*p < c.get(j, 0)*(-u):
                j, p = i, -u
        if j is None:
            return True
        # Solve for N[j] and substitute. Slot j now holds the old B.
        new = {i: -z for i, z in w.items()}
        new[j] = -ag
        for k, (a, v, b) in enumerate(system):
            if k == r or j not in v:
                continue
            u = v[j]
            t = {i: p*z for i, z in v.items() if i != j}
            for i, z in new.items():
                t[i] = t.get(i, 0)-u*z
                if not t[i]:
                    del t[i]
            a, b = p*a, p*b+u*hb
            factor = gcd(a, b, *t.values())
            if factor > 1:
                a, b = a//factor, b//factor
                t = {i: z//factor for i, z in t.items()}
            system[k] = a, t, b
        system[r] = p, new, -hb
    raise RuntimeError("Pivot limit reached")
