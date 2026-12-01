"""Check divisor-sum identities and strong connectivity in Flammenkamp's mpn.gz."""

import argparse
import collections
import gzip
import math


def reachable(graph, start):
    visited = {start}
    pending = [start]
    while pending:
        for neighbor in graph[pending.pop()]:
            if neighbor not in visited:
                visited.add(neighbor)
                pending.append(neighbor)
    return len(visited) == len(graph)


def check_row(row):
    fields = row.rstrip("\n").split("|")
    multiplier = ord(fields[0]) - ord("a") + 1
    if multiplier < 3:
        return None

    exponents = {}
    for token in fields[6].split("."):
        prime, marker, exponent = token.partition("^")
        exponents[int(prime)] = int(exponent) if marker else 1

    powers = {p: p**a for p, a in exponents.items()}
    sigmas = {p: (value * p - 1) // (p - 1) for p, value in powers.items()}
    if math.prod(sigmas.values()) != multiplier * math.prod(powers.values()):
        raise ValueError(f"Divisor-sum identity failed for {fields[2]}")

    forward = {p: [] for p in powers}
    reverse = {p: [] for p in powers}
    for source, sigma in sigmas.items():
        for target in powers:
            if sigma % target == 0:
                forward[source].append(target)
                reverse[target].append(source)
    start = next(iter(powers))
    return multiplier, reachable(forward, start) and reachable(reverse, start)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", help="path to the compressed mpn.gz table")
    args = parser.parse_args()
    counts = collections.Counter()
    with gzip.open(args.archive, mode="rt", encoding="latin-1") as rows:
        for row in rows:
            result = check_row(row)
            if result is not None:
                counts[result] += 1
    for (multiplier, strongly_connected), count in sorted(counts.items()):
        print(multiplier, strongly_connected, count)
    print("Total rows checked", sum(counts.values()))


if __name__ == "__main__":
    main()
