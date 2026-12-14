"""Check the public README's ranked, emoji-only, four-column results tables."""

from pathlib import Path
import re
import sys


HEADINGS = ["Problem", "Lean verification status"] * 2
DIVIDER = re.compile(r":?-+:?")
PROBLEM = re.compile(r"\*\*([1-9][0-9]*)\.\*\*\s+\[(?:\\\||[^|])+\]\(results/([^/|\s]+)/\)")
STATUS = {"✅", "🟢", "🟡", "⬜"}


def cells(line: str) -> list[str]:
    parts = re.split(r"(?<!\\)\|", line.strip())
    if len(parts) != 6 or parts[0] or parts[-1]:
        raise ValueError(f"Expected four cells: {line}")
    return [part.strip() for part in parts[1:-1]]


TOP_TARGET = 50


def top_size(ranks: list[int]) -> int:
    """Entries in the visible table: the tie boundary nearest TOP_TARGET (fewer on a tie)."""
    bounds = [i + 1 for i in range(len(ranks)) if i + 1 == len(ranks) or ranks[i + 1] != ranks[i]]
    return min(bounds, key=lambda bound: (abs(bound - TOP_TARGET), bound))


def parse_results(readme: str) -> list[tuple[int, str, str]]:
    """Return (competition rank, slug, emoji) in reading order.

    The Results section holds a visible table with the top-ranked entries and, when more
    entries exist, a second table inside a <details> dropdown. Each table is read down its
    left half, then its right half.
    """
    _, heading, section = readme.partition("\n## Results\n")
    section = section.split("\n## ", 1)[0]
    blocks = []
    lines = section.splitlines()
    index = 0
    while index < len(lines):
        if lines[index].startswith("| "):
            start = index
            while index < len(lines) and lines[index].startswith("|"):
                index += 1
            blocks.append((start, lines[start:index]))
        else:
            index += 1
    if not heading or not blocks or len(blocks) > 2:
        raise ValueError("README.md needs a ranked four-column Results table, optionally followed by one more in a dropdown.")

    entries = []
    seen = set()
    sizes = []
    for table_index, (_, table) in enumerate(blocks):
        if (
            len(table) < 3
            or cells(table[0]) != HEADINGS
            or not all(DIVIDER.fullmatch(cell) for cell in cells(table[1]))
        ):
            raise ValueError("README.md needs nonempty ranked four-column Results tables.")
        rows = [cells(row) for row in table[2:]]
        before = len(entries)
        for offset in (0, 2):
            for row_index, row in enumerate(rows):
                problem, status = row[offset:offset + 2]
                if not problem and not status and offset == 2 and row_index == len(rows) - 1:
                    continue
                match = PROBLEM.fullmatch(problem)
                if not match or status not in STATUS:
                    raise ValueError(f"Each result needs a bold rank, result link and one verification emoji: {table[row_index + 2]}")
                rank, slug = int(match[1]), match[2]
                if slug in seen:
                    raise ValueError(f"Duplicate README result: {slug}")
                if rank != len(entries) + 1 and (not entries or rank != entries[-1][0]):
                    raise ValueError(f"Invalid competition rank {rank} for {slug} at position {len(entries) + 1}")
                if table_index and len(entries) == before and entries and rank == entries[-1][0]:
                    raise ValueError(f"Tied rank {rank} is split between the visible table and the dropdown")
                seen.add(slug)
                entries.append((rank, slug, status))
        sizes.append(len(entries) - before)

    expected = top_size([rank for rank, _, _ in entries])
    if sizes[0] != expected:
        raise ValueError(f"The visible Results table must end at the tie boundary nearest {TOP_TARGET} entries: {expected} entries, not {sizes[0]}")
    if (len(blocks) == 2) != (expected < len(entries)):
        raise ValueError("Put every entry after the visible table in one dropdown table")
    if len(blocks) == 2:
        between = "\n".join(lines[blocks[0][0] + len(blocks[0][1]):blocks[1][0]])
        after = "\n".join(lines[blocks[1][0] + len(blocks[1][1]):])
        if "<details>" not in between or "<summary>" not in between or "</details>" not in after:
            raise ValueError("The second Results table belongs inside a <details> dropdown")
    return entries


def main() -> int:
    readme = Path(__file__).resolve().parents[1] / "README.md"
    try:
        entries = parse_results(readme.read_text(encoding="utf-8"))
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    print(f"Checked {len(entries)} README importance ranks and verification emojis.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
