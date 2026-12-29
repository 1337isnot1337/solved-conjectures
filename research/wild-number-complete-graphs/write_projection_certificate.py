"""Verify or regenerate the four Lean certificate files for three homes.

With check_projection.py on the Python path, run
    python3 write_projection_certificate.py
to compare against the existing files in the current directory or
    python3 write_projection_certificate.py --output NEW_DIRECTORY
to regenerate them. The Lean proof itself uses neither Python nor the search.
"""

import argparse
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

from check_projection import (
    CELLS,
    EDGES,
    EXPOSED,
    FREE,
    LAYOUTS,
    MARGIN,
    NAMES,
    PAIRS,
    TO_B,
    TO_C,
    UNIT,
    candidates,
    cases,
    check,
    condition,
    direct,
    price,
    profiles,
    relabel,
    residual,
    vector,
    works,
)


PERMS = tuple(permutations(NAMES))


@cache
def choose_graph(T, roles):
    """Stop the greedy search as soon as the prefix verifies the inequality."""
    costs = [
        tuple(map(sum, zip(*(vector(p, f, r) for p, r in zip(T, roles)))))
        for f in (False, True)
    ]
    values = [
        (3600 - 12 * UNIT - min(a, b) - 80 * (6 - (4 in X) - 2 * (5 in X)))
        for (X, _, _), a, b in zip(LAYOUTS, *costs)
    ]
    order = sorted((j for j in range(45) if values[j] > 0), key=lambda j: -values[j])
    for length in range(3):
        for skip in combinations(range(10), length):
            for k in range(1, 10):
                for h in range(1, 16):
                    degrees = [0] * 10
                    singles = [0] * 6
                    total = 0
                    moves = []
                    for index, e in enumerate(order):
                        a, b = EDGES[e]
                        x, y = LAYOUTS[e][0]
                        if index in skip or max(degrees[a], degrees[b]) >= k:
                            continue
                        if max(singles[x], singles[y]) >= h:
                            continue
                        degrees[a] += 1
                        degrees[b] += 1
                        singles[x] += 1
                        singles[y] += 1
                        total += values[e]
                        moves.append(e + 45 * (costs[1][e] < costs[0][e]))
                        if total >= 2160 * k + 240 * h + MARGIN:
                            return h, k, moves
    return None


def selected(L, i):
    """Recover an incidence prescription attaining each guaranteed count."""
    possible, choices = candidates(L, i)
    for event, n in choices.items():
        for j, t in product(NAMES, repeat=2):
            ci = PAIRS.index(tuple(sorted((i, t))))
            if (1 + (t == i)) * L[j][ci] - (i != j and i != t) != n:
                continue
            if event == tuple(x for x in possible if x[j] == t):
                yield (j, t), event, n
                break
        else:
            raise AssertionError((event, n))


def anchors(L):
    for k in NAMES:
        order = i, j, k = ((k + 1) % 3, (k + 2) % 3, k)
        for (u, U, a), (v, V, b) in product(selected(L, i), selected(L, j)):
            if a == b == 1 and any(x.index(j) == y.index(i) for x in U for y in V):
                continue
            family = []
            for x, y, z in product(U, V, candidates(L, k)[0]):
                D = tuple((z, x, y)[(h - k) % 3] for h in NAMES)
                T = residual(L, D)
                if min(map(min, T)) >= 0:
                    family.append((T, D))
            yield order, u, v, family


def all_roles(T, D):
    """Follow the placement order in Lean, retaining only sorted labels."""
    home, bc, dc = (x.index(0) for x in D)
    for i, j in product(NAMES, repeat=2):
        if any(T[c][0] != (c == i) + (c == j) for c in NAMES):
            continue
        inner = i, i, j, j, 0, home
        tag = 0, 0, int(i == j), int(i == j), FREE, EXPOSED
        for bits in range(64):
            B = tuple((c + 1 + ((bits >> t) & 1)) % 3 for t, c in enumerate(inner))
            C = tuple(3 - b - c for b, c in zip(B, inner))
            if any(
                B.count(c) != T[c][3] + (c == bc) or C.count(c) != T[c][4] + (c == dc)
                for c in NAMES
            ):
                continue
            for x, y in product(CELLS, repeat=2):
                if B[x] != bc or C[y] != dc:
                    continue
                key = tuple(4 * B[t] + 2 * (t == x) + (t == y) for t in CELLS)
                if i > j or key[0] > key[1] or key[2] > key[3]:
                    continue

                def role(c, t):
                    if c == inner[t]:
                        return tag[t]
                    if c == B[t]:
                        return EXPOSED if t == x else TO_B
                    return EXPOSED if t == y else TO_C

                yield tuple(tuple(role(c, t) for t in CELLS) for c in NAMES)


def rotate(s, p):
    return tuple(tuple(p.index(s[i][c]) for c in p) for i in p)


def family_plan(L):
    """Choose one passing anchor pair, retaining every signature triple."""
    def key(attempt):
        family = attempt[-1]
        return sum(
            min(len(condition(t, d, k)[1]) for k in NAMES) for t, d in family if not direct(t)
        ), len(family)

    for order, u, v, family in sorted(anchors(L), key=key):
        plans = []
        for T, D in family:
            if direct(T):
                orient = int(sum(price(p, False) for p in T) + 18 * 30780 + 1008 > 729000)
                p = (0, 2, 1) if orient else (0, 1, 2)
                plans.append((rotate(D, order), tuple(order.index(i) for i in p), []))
                continue
            if check(T, D) is None:
                break
            for k in sorted(NAMES, key=lambda k: len(condition(T, D, k)[1])):
                t, opts = condition(T, D, k)
                if not all(works(t, r) for r in opts):
                    continue
                p = tuple((k + i) % 3 for i in NAMES)
                gs = [choose_graph(t, r) for r in all_roles(t, rotate(D, p))]
                assert gs and all(gs), (T, D, k)
                plans.append((rotate(D, order), tuple(order.index(i) for i in p), gs))
                break
            else:
                raise AssertionError()
        else:
            u, v = [tuple(order.index(a) for a in w) for w in (u, v)]
            outL = relabel(L, order)
            return outL, u, v, sorted(plans)
    raise AssertionError(L)


def all_profiles():
    """Each row lists the internal counts in one team, in lexicographic order."""
    rows = [v for v in product(range(4), repeat=3) if sum(v) == 3]
    profs = [{p[:3]: p for p in profiles(i)} for i in NAMES]
    for mat in product(rows, repeat=3):
        if all(col in p for p, col in zip(profs, zip(*mat))):
            yield tuple(p[col] for p, col in zip(profs, zip(*mat)))


def seq(L, f=lambda x: str(x), n=0):
    sep = ",\n" + " " * n if n else ","
    return "[" + sep.join(f(x) for x in L) + "]"


def tri(L):
    return "⟨" + ",".join(map(str, L)) + "⟩"


def pair(L):
    return "(" + ",".join(map(str, L)) + ")"


def sig(s):
    return "!" + seq(s, lambda p: "!" + seq(p))


def prof(L):
    return "!" + seq(L, tri)


def graph(g):
    h, k, moves = g
    return f"({h},{k},{seq(moves)})"


def rows():
    for i, (L, u, v, P) in enumerate(plans):
        for j, (s, p, G) in enumerate(P):
            if G:
                yield f"{i:02d}_{j:02d}", relabel(residual(L, s), p), rotate(s, p), G


def solve(r):
    n, T, s, G = r
    return f"""def layoutProof{n} : ProjLayoutProof :=
  projSolve {prof(T)} {sig(s)}
    {seq(G,graph,6)} (by decide +kernel)
"""


def family(i):
    L, u, v, P = plans[i]

    def branch(row):
        j, (s, p, G) = row
        return (
            f"({PERMS.index(tuple(p))},"
            + (f"some layoutProof{i:02d}_{j:02d}" if G else "none")
            + ")"
        )

    return f"""private def profile{i:02d} : ProjProfiles := {prof(L)}

private def plan{i:02d} : {{L : ProjProfiles // ProjPlan L}} :=
  ⟨profile{i:02d}, projPlan_sound {pair(u)} {pair(v)}
    {seq(enumerate(P),branch,6)} (by decide +kernel)⟩
"""


def output(rows, n):
    r = """import WildProjectionPlan
import Mathlib.Data.Fin.VecNotation

/-!
# Layout certificates

Each entry specifies the residual matching profiles and the three
signatures. For every sorted placement the three fields are the two
incidence bounds followed by the list of oriented layouts.
-/

namespace WildFour.Factorization
set_option maxHeartbeats 0
set_option maxRecDepth 8192

"""
    r += "\n".join(solve(x) for x in rows)
    r += "\nend WildFour.Factorization\n"
    save(f"WildProjectionCases{n}.lean", r)


def certificate():
    cases = "".join(f"import WildProjectionCases{k}\n" for k in "ABC")
    r = (
        "import WildProjectionPlan\n"
        + cases
        + """
/-!
# Prescriptions for the 99 representative profiles

The first two ordered pairs specify the required incidences. Each
remaining pair gives a permutation of the teams and an optional family
of layouts. An absent family selects the direct price bound.
-/

namespace WildFour.Factorization
set_option maxHeartbeats 0
set_option maxRecDepth 8192

"""
    )
    r += "\n".join(map(family, range(99)))
    r += "\nprivate def known : List {L : ProjProfiles // ProjPlan L} :=\n  ["
    r += ",\n   ".join(
        ",".join(f"plan{k:02d}" for k in range(i, min(99, i + 12))) for i in range(0, 99, 12)
    )
    r += "]\n\n/- A representative number and a permutation number for every labelled matrix. -/\n"
    r += "private def orders : List (ℕ × ℕ) :=\n  ["
    r += ",\n   ".join(
        ",".join(pair(x) for x in proof[k : k + 12]) for k in range(0, len(proof), 12)
    )
    r += """]

theorem projCertified {L : ProjProfiles} (h : ProjValid L) :
    ∃ p : Equiv.Perm (Fin 3), ProjPlan (projPerm L p) :=
  h.cover (known := known) (indices := orders) (by decide +kernel)

end WildFour.Factorization
"""
    save("WildProjectionCertificate.lean", r)


def save(name, text):
    if destination is None:
        if Path(name).read_text(encoding="utf-8") != text:
            raise AssertionError(f"Unexpected file contents in {name}")
        print("Verified", name)
    else:
        (destination / name).write_text(text, encoding="utf-8")
        print("Wrote", name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    destination = parser.parse_args().output
    if destination is not None:
        destination.mkdir()
    plans = [family_plan(L) for L in cases()]
    lookup = {P: j for j, (P, *_) in enumerate(plans)}
    proof = []
    for L in all_profiles():
        proof.append(
            next(
                (lookup[relabel(L, p)], i)
                for i, p in enumerate(PERMS)
                if relabel(L, p) in lookup
            )
        )
    witnesses = list(rows())
    if (len(proof), len(plans), len(witnesses), sum(len(row[3]) for row in witnesses)) != (
        520,
        99,
        173,
        780,
    ):
        raise AssertionError("Unexpected profile or orientation counts")
    output(witnesses[:63], "A")
    output(witnesses[63:119], "B")
    output(witnesses[119:], "C")
    certificate()
