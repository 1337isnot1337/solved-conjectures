"""Recompute the finite residue table in the coordinate-pair proof."""

from pathlib import Path


def check_residues():
    proof = Path(__file__).with_name("axis-pairs.md").read_text(encoding="utf-8")
    for d, p in [(9, 3), (49, 7), (81, 3), (529, 23)]:
        e = (d - 1) // 2
        sizes = [s for s in range(1, d) if s * (s - 1) % e == 0]
        if any(s % p == 0 for s in sizes):
            raise ValueError(f"undefined affine average at order {d}")
        low = [s for s in sizes if s <= e]
        row = f"| ${d}$ | ${','.join(map(str, low))}$ |"
        if row not in proof or sizes != low + [s + e for s in low]:
            raise ValueError(f"incorrect list at order {d}")
        print(d, len(sizes), "admissible sizes, all prime to", p)


if __name__ == "__main__":
    check_residues()
