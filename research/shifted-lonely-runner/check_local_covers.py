"""Check the rational claims used in LOCAL-COVERS.md and FROZEN-82.md."""

import argparse
from fractions import Fraction
import json
from math import gcd, lcm
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
checks = runpy.run_path(str(HERE / "check_new_covers.py"))
generate = runpy.run_path(str(checks["ORIGINAL"] / "generate_lean.py"))
require = checks["require"]
# Radius, number of contact times, small and large phase bounds, directed cycles.
CLAIMS = {
    79: ("3/242", 4, "7/816750", "51/320000", [(82, 160)]),
    80: ("201/16474", 5, "1/205925", "169813/527168000", [(78, 86, 160)]),
    81: ("3/247", 4, "1/92625", "9/32800", [(2, 492)]),
    82: ("1/84", 46, "7/570000", "17/13280",
         [(2*a, 168 - 2*a) for a in range(1, 42) if gcd(a, 84) == 1]),
    83: ("3/254", 4, "1/127000", "177/320000", [(94, 160)]),
    84: ("70/5959", 8, "3/297950", "429/2586206", [(10, 158, 700)]),
}


# Positive, negative and coupled speeds, then a time witnessing sharpness.
# Zero marks absence of a coupled runner.
BREAKS = {
    79: (70, 92, 0, "1774747/6534000"),
    80: (154, 10, 0, "492211/1647400"),
    81: (98, 160, 0, "10408/92625"),
    82: (142, 48, 26, "3485467/15960000"),
    83: (2, 196, 0, "371/63500"),
    84: (42, 130, 0, "284111/1191800"),
}


def distance(x):
    residue = x % 1
    return min(residue, 1 - residue)


def check_extension(tracks, den, g, contacts):
    """Check the contact arithmetic, fixed submaximum and gaps for the 82-runner row."""
    require(all(Fraction(a, 168) in contacts for a in (5, 11, 31)), "missing anchors")
    y = Fraction(84913, 7140000)
    shifts = [(w, Fraction(b, den)) for w, b in tracks]
    groups = {}
    for t, (u, v) in contacts.items():
        a = round(168*t)
        d = 168000*t - 1000*a
        require(a % 2 == 1 and d.denominator == 1, "contact time grid")
        groups.setdefault(int(d), []).append((u, v))
        for w, s in shifts:
            if w not in (u, v):
                require(distance(w*t + s) > g + w*(g-y)/2, "third runner in gap")
    minima = {d: (min(u for u, v in pairs), min(v for u, v in pairs))
              for d, pairs in groups.items()}
    speeds = {-7: 2, -2: 22, -1: 10, 0: 34, 1: 58, 2: 74}
    require(minima == {d: (v, v) for d, v in speeds.items()}, "contact speed minima")
    for d, v in speeds.items():
        require(Fraction(9, v) <= Fraction(2-d, 2) + Fraction(7+d, 74), "interpolation")

    # With shifts in [0,1) and y < 1/2, only lifts 0 through w+1 can meet [0,1].
    intervals = sorted(((k-s-y)/w, (k-s+y)/w)
                       for w, s in shifts for k in range(w + 2))
    end = Fraction(0)
    gaps = []
    for left, right in intervals:
        if end >= 1:
            break
        if left > end:
            gaps.append((end, left))
        end = max(end, right)
    expected = sorted((t - (g-y)/u, t + (g-y)/v) for t, (u, v) in contacts.items())
    require(end >= 1 and gaps == expected, "unexpected gaps")

    t0 = Fraction(867971, 4760000)
    require(min(distance(w*t0 + s) for w, s in shifts) == y, "fixed submaximum")
    for m in range(2, 6):
        require(distance(84*m*t0 - Fraction(m, 2)) > y + g, "added runner near submaximum")
    print(f"  {len(gaps)} gaps at {y}, contact minima {speeds}, fixed submaximum at {t0}")


def check_local(row):
    n = row["n"]
    speeds = set(range(2, 2*n + 3, 2)) - {4, 16, 20, 40, 96, 120}
    speeds.update([3, 5, 9, 15, 45])
    if n in (81, 83, 84):
        old, new = {81: (164, 492), 83: (168, 196), 84: (168, 700)}[n]
        speeds.remove(old)
        speeds.add(new)
    require(sorted(speeds) == row["speeds"], "unexpected speed set")

    tracks, den, radius, chain, time = generate["witnesses"](row)
    require(time == Fraction(row["time"]), "different attaining time")
    g = Fraction(radius, den)
    claimed, count, small, large, cycles = CLAIMS[n]
    eps, box = Fraction(small), Fraction(large)
    require(0 < eps <= box and g + box < Fraction(1, 2), "phase bounds")
    require(g == Fraction(claimed), "unexpected radius")
    require(g + eps < Fraction(1, n + 1), "strict margin")

    # Each selected arc (v, c) is [(c-g)/v, (c+g)/v].
    arcs = [(tracks[i][0], k - Fraction(tracks[i][1], den)) for i, k in chain]
    require(arcs[0][1] <= g - eps and arcs[-1][1] >= arcs[-1][0] - g + eps,
            "insufficient endpoint margin")
    witnesses = {}
    contacts = {}
    for (u, c), (v, d) in zip(arcs, arcs[1:]):
        h = (u*d - v*c) / (u + v)
        if h < g:
            continue
        require(h == g and u != v, "invalid contact")
        t = (c + g) / u
        require(0 <= t < 1 and t not in contacts, "contact time")
        contacts[t] = (u, v)
        # All contacts are strict for the remaining runners. For the
        # large box use one sufficiently clear contact per directed edge.
        room = min((distance(w*t + Fraction(b, den)) - g) / (2 + Fraction(2*w, u + v))
                   for w, b in tracks if w not in (u, v))
        require(room > 0, f"third runner at {t}")
        if room >= box:
            witnesses.setdefault((u, v), t)
    expected = {(u, v) for cycle in cycles for u, v in zip(cycle, cycle[1:] + cycle[:1])}
    require(len(contacts) == count, "unexpected contact count")
    require(set(contacts.values()) == expected, "unexpected contact graph")
    require(set(witnesses) == expected, "missing edge witness")
    print(f"  {len(chain)} arcs, {len(contacts)} contacts, {len(expected)} directed edges, "
          f"phase bounds {eps}, {box}")
    if n == 82:
        check_extension(tracks, den, g, contacts)
    chain = robust_chain(tracks, den, g, eps, expected)
    check_escape(n, tracks, den, g, eps, expected)
    return witnesses, chain


def robust_chain(tracks, den, g, eps, edges):
    """Sweep at g-eps. Bridge remaining gaps by certified directed changes."""
    h = g - eps
    arcs = []
    for i, (v, a) in enumerate(tracks):
        for k in range(v + 2):
            c = k - Fraction(a, den)
            if -h <= c <= v + h:
                arcs.append(((c-h)/v, (c+h)/v, i, k))
    arcs.sort()
    chain = []
    end, cursor, extra = Fraction(0), 0, 0
    while end < 1:
        best, pick = end, None
        while cursor < len(arcs) and arcs[cursor][0] <= end:
            _, right, i, k = arcs[cursor]
            if right > best:
                best, pick = right, (i, k)
            cursor += 1
        if pick is None:
            require(chain and cursor < len(arcs), "endpoint not covered")
            left, best, i, k = arcs[cursor]
            cursor += 1
            pick = i, k
            u, v = tracks[chain[-1][0]][0], tracks[i][0]
            # The two arcs first meet at radius H.
            H = h + (left - end) * u * v / (u + v)
            if (u, v) not in edges or H > g:
                require(any(a == u and z <= v and
                            H + eps * (v + 2*u - z) / (u + v) <= g
                            for a, z in edges), "no compensating edge")
                extra += 1
        chain.append(pick)
        end = best
    print(f"  robust chain of {len(chain)} arcs, {extra} compensated links")
    return chain


def check_escape(n, tracks, den, g, eps, edges):
    """At a given time, move twice the proposed distance without changing any cycle."""
    u, v, z, stamp = BREAKS[n]
    t = Fraction(stamp)
    direction = {u: 1, v: -1, z: Fraction(z, u)}
    require(all(abs(x) <= 1 for x in direction.values()), "oversized direction")
    require(all(b*direction.get(a, 0) == a*direction.get(b, 0) for a, b in edges),
            "direction changes a cycle")
    require(all(distance(Fraction(a, den) + w*t + 2*eps*direction.get(w, 0)) >= g + eps
                for w, a in tracks), "missing sharpness witness")


def write_lean(row, directory, witnesses, chain):
    n = row["n"]
    eps, box = map(Fraction, CLAIMS[n][2:4])
    g, t = Fraction(row["gamma"]), Fraction(row["time"])
    u, v, z, stamp = BREAKS[n]
    escape = Fraction(stamp)
    q = lcm(row["shift_den"], g.denominator, eps.denominator, box.denominator,
            escape.denominator, *(s.denominator for s in witnesses.values()))
    factor = q // row["shift_den"]
    tracks = generate["lean_list"](
        [f"({w}, {a * factor})" for w, a in zip(row["speeds"], row["shift_num"], strict=True)], 5)
    arcs = generate["lean_list"]([f"({i}, {k})" for i, k in chain], 10)
    edges = generate["lean_list"](
        [f"⟨{a}, {b}, {int(q*s)}⟩" for (a, b), s in sorted(witnesses.items())], 3)
    source = f"""import ShiftedLonelyRunnerLocal

namespace ShiftedLonelyRunner.LocalCovers
open LocalProfile

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def row{n} : Row where
  tracks := {tracks}
  scale := {q}
  radius := {int(g*q)}
  time := {t.numerator} / {t.denominator}

private def chain{n} : List (ℕ × ℕ) := {arcs}

def edges{n} : List Contact := {edges}

theorem verified{n} : row{n}.Verified {n} :=
  verified_of_checks (chain := chain{n}) (by decide +kernel) (by decide)

theorem formula{n} : Formula row{n} edges{n} {int(q*eps)} {int(q*box)} :=
  formula_of_checks (chain := chain{n}) (by decide +kernel) (by decide)

theorem sharp{n} : Sharp row{n} edges{n} {int(q*eps)} :=
  sharp_of_escape (d := {u}) (t := {int(q*escape)})
    (D := fun i => if i = {u} then {u} else if i = {v} then -{u} else if i = {z} then {z} else 0)
    (by decide +kernel)

end ShiftedLonelyRunner.LocalCovers
"""
    (directory / f"Cover{n}.lean").write_text(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path, help="write Lean certificates for the six fixed rows")
    args = parser.parse_args()
    records = json.loads((HERE / "local-covers.json").read_text())
    require([row["n"] for row in records] == list(CLAIMS), "unexpected runner counts")
    if args.lean_dir:
        args.lean_dir.mkdir(parents=True, exist_ok=True)
    for row in records:
        checks["check"](row)
        witnesses, chain = check_local(row)
        if args.lean_dir:
            write_lean(row, args.lean_dir, witnesses, chain)


if __name__ == "__main__":
    main()
