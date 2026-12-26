"""Check the rational claims used in LOCAL-COVERS.md and FROZEN-82.md."""

import argparse
from fractions import Fraction
import json
from math import gcd
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
checks = runpy.run_path(str(HERE / "check_new_covers.py"))
generate = runpy.run_path(str(checks["ORIGINAL"] / "generate_lean.py"))
require = checks["require"]
EPS = Fraction(1, 10**6)
# Claimed radius, number of contact times, reciprocal box size and directed cycles.
CLAIMS = {
    79: ("3/242", 4, 10000, [(82, 160)]),
    80: ("201/16474", 5, 5000, [(78, 86, 160)]),
    81: ("3/247", 4, 5000, [(2, 492)]),
    82: ("1/84", 46, 2000, [(2*a, 168 - 2*a) for a in range(1, 42) if gcd(a, 84) == 1]),
    83: ("3/254", 4, 2000, [(94, 160)]),
    84: ("70/5959", 8, 20000, [(10, 158, 700)]),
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
    claimed, count, reciprocal, cycles = CLAIMS[n]
    require(g == Fraction(claimed), "unexpected radius")
    require(g + EPS < Fraction(1, n + 1), "strict margin")

    # Each selected arc (v, c) is [(c-g)/v, (c+g)/v].
    arcs = [(tracks[i][0], k - Fraction(tracks[i][1], den)) for i, k in chain]
    require(arcs[0][1] <= g - EPS and arcs[-1][1] >= arcs[-1][0] - g + EPS,
            "insufficient endpoint margin")
    box = Fraction(1, reciprocal)
    contacts = {}
    for (u, c), (v, d) in zip(arcs, arcs[1:]):
        h = (u*d - v*c) / (u + v)
        if h < g:
            require(h <= g - EPS, "insufficient overlap margin")
            continue
        require(h == g and u != v, "invalid contact")
        t = (c + g) / u
        require(0 <= t < 1 and t not in contacts, "contact time")
        contacts[t] = (u, v)
        for w, b in tracks:
            if w in (u, v):
                continue
            margin = box * (2 + Fraction(2*w, u + v))
            require(distance(w*t + Fraction(b, den)) >= g + margin,
                    f"insufficient clearance at {t}, speed {w}")
    expected = {(u, v) for cycle in cycles for u, v in zip(cycle, cycle[1:] + cycle[:1])}
    require(len(contacts) == count, "unexpected contact count")
    require(set(contacts.values()) == expected, "unexpected contact graph")
    print(f"  {len(chain)} arcs, {len(contacts)} contact times, {len(expected)} edges, box {box}")
    if n == 82:
        check_extension(tracks, den, g, contacts)


def write_lean(row, directory):
    n = row["n"]
    source = ("import Conjectures.ShiftedLonelyRunnerCertificate\n\n"
              "namespace ShiftedLonelyRunner.LocalCovers\n\n"
              "set_option maxRecDepth 24000\nset_option maxHeartbeats 0\n\n"
              + generate["row_declarations"](row)
              + f"\n#print axioms verified{n}\nend ShiftedLonelyRunner.LocalCovers\n")
    (directory / f"Cover{n}.lean").write_text(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path, help="write Lean certificates for the six fixed rows")
    args = parser.parse_args()
    records = json.loads((HERE / "local-covers.json").read_text())
    require([row["n"] for row in records] == list(CLAIMS), "unexpected runner counts")
    for row in records:
        checks["check"](row)
        check_local(row)
    if args.lean_dir:
        args.lean_dir.mkdir(parents=True, exist_ok=True)
        for row in records:
            write_lean(row, args.lean_dir)


if __name__ == "__main__":
    main()
