"""Exact elimination and finite periodic-shadow checks."""
from itertools import product

import sympy as sp


def main():
    u, v = sp.symbols("u v", nonzero=True)
    expr = u * v * ((u - 1) * (1 / v - 1) - (v - 1) * (1 / u - 1))
    assert sp.cancel(expr + (u - 1) * (v - 1) * (u - v)) == 0
    tested = rigid = 0
    for n in range(1, 14):
        for tail in product((0, 1), repeat=n - 1):
            row = (1, *tail)
            sites = [i for i, a in enumerate(row) if a]
            # Distances 1..n cover all positive residues in the infinite lift.
            profiles = {
                tuple(row[(i + k) % n] + row[(i - k) % n]
                      for k in range(1, n + 1))
                for i in sites
            }
            tested += 1
            if len(profiles) != 1:
                continue
            gaps = [b - a for a, b in zip(sites, sites[1:] + [n])]
            assert len(set(gaps)) == 1 or (
                len(set(gaps)) == 2
                and all(gaps[j] != gaps[(j + 1) % len(gaps)] for j in range(len(gaps)))
            )
            rigid += 1
    print(f"Exact elimination; {tested} patterns checked, {rigid} homogeneous.")


if __name__ == "__main__":
    main()
