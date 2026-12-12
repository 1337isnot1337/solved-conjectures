"""Replay the induced width construction on labelled triangle-trees and chord packs."""

from collections import Counter, defaultdict
from itertools import combinations
import random


def path(tree, start, finish):
    parents = {start: None}
    queue = [start]
    for site in queue:
        if site == finish:
            break
        for other in tree[site]:
            if other not in parents:
                parents[other] = site
                queue.append(other)
    result = [finish]
    while result[-1] != start:
        result.append(parents[result[-1]])
    return result[::-1]


def layout(tree, bags):
    leaves = [i for i in tree if len(tree[i]) <= 1]
    if len(leaves) == 1:
        return bags[:]
    branches = {i for i in tree if len(tree[i]) > 2}
    spine = next(line for a, b in combinations(leaves, 2)
                 if branches <= set(line := path(tree, a, b)))
    result = []
    for j, vertex in enumerate(spine):
        arms = []
        for start in sorted(tree[vertex] - set(spine)):
            arm = [vertex, start]
            while len(tree[arm[-1]]) == 2:
                arm.append(next(iter(tree[arm[-1]] - {arm[-2]})))
            arms.append(arm[1:])
        if len(arms) == 2:
            keep = bags[spine[j - 1]] & bags[vertex]
            result.extend(bags[i] | keep for i in reversed(arms.pop(0)))
        result.append(bags[vertex])
        if arms:
            keep = bags[spine[j + 1]] & bags[vertex]
            result.extend(bags[i] | keep for i in arms[0])
    return result


def instance(rng, size):
    faces = [{0, 1, 2}]
    colors = [0, 1, 2]
    degree = [2, 2, 2]
    tree = defaultdict(set, {0: set()})
    edges = set(combinations(range(3), 2))
    for site in range(3, size):
        options = [edge for edge in sorted(edges) if max(degree[v] for v in edge) < 5]
        if not options:
            break
        a, b = rng.choice(options)
        parent = rng.choice([i for i, bag in enumerate(faces) if {a, b} <= bag])
        tree[parent].add(len(faces))
        tree[len(faces)].add(parent)
        faces.append({a, b, site})
        colors.append(3 - colors[a] - colors[b])
        degree[a] += 1
        degree[b] += 1
        degree.append(2)
        edges.update(((a, site), (b, site)))
    return faces, colors, degree, tree, edges


def check(rng, data):
    faces, colors, degree, tree, native = data
    candidates = []
    for color in range(3):
        incidence = defaultdict(set)
        label = {}
        for i, face in enumerate(faces):
            owner = next(v for v in face if colors[v] == color)
            opposite = tuple(sorted(face - {owner}))
            incidence[owner].add(opposite)
            incidence[opposite].add(owner)
            label[frozenset((owner, opposite))] = i
        owners = [v for v in range(len(colors)) if colors[v] == color and degree[v] < 5]
        for a, b in combinations(owners, 2):
            route = path(incidence, a, b)
            labels = [label[frozenset((u, v))] for u, v in zip(route, route[1:])]
            candidates.append((a, b, labels))
    rng.shuffle(candidates)
    used = set()
    degrees = degree.copy()
    bags = [face.copy() for face in faces]
    edges = native.copy()
    for a, b, labels in candidates:
        if used.isdisjoint(labels) and max(degrees[a], degrees[b]) < 5:
            used.update(labels)
            degrees[a] += 1
            degrees[b] += 1
            edges.add((a, b))
            anchor = rng.choice((a, b))
            for site in labels:
                for i in path(tree, labels[0], site):
                    bags[i].add(anchor)
    for v in range(len(colors)):
        containing = [i for i, bag in enumerate(bags) if v in bag]
        assert all(v in bags[j] for i in containing for j in path(tree, containing[0], i))
    assert all(any({a, b} <= bag for bag in bags) for a, b in edges)
    width = max(map(len, bags))
    adhesion = max((len(bags[i] & bags[j]) for i in tree for j in tree[i]), default=0)
    assert width <= 6 and adhesion <= 5
    leaves = sum(len(tree[i]) <= 1 for i in tree)
    assert leaves <= degree.count(2)
    if leaves <= 4:
        ordered = layout(tree, bags)
        assert max(map(len, ordered)) <= 11
        for vertex in range(len(colors)):
            positions = [j for j, bag in enumerate(ordered) if vertex in bag]
            assert len(positions) == 1 + positions[-1] - positions[0]
        order = sorted(range(len(colors)), key=lambda v: next(j for j, b in enumerate(ordered) if v in b))
        seen = set()
        for v in order:
            seen.add(v)
            assert sum((a in seen) != (b in seen) for a, b in edges) <= 50
    return leaves, len(edges - native), width, adhesion


def main():
    rng = random.Random(375)
    seen = Counter()
    peaks = [0] * 3
    for _ in range(800):
        data = instance(rng, rng.randrange(3, 45))
        for _ in range(3):
            leaves, *observed = check(rng, data)
            seen[min(leaves, 5)] += 1
            peaks = list(map(max, zip(peaks, observed)))
    assert set(seen) == {1, 2, 3, 4, 5} and peaks[0] >= 5
    print(f"Checked {sum(seen.values())} chord packs, including {sum(seen[k] for k in range(1,5))} spine layouts.")
    print(f"Observed maxima: {peaks[0]} chords, {peaks[1]} bag sites, {peaks[2]} separator sites.")


if __name__ == "__main__":
    main()
