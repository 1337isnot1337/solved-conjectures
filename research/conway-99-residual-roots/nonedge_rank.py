"""Check the two-star rank over F7 for nonadjacent roots. Requires C++20."""
import os
from pathlib import Path
import subprocess
import tempfile


def partitions(n, least=3):
    if n == 0:
        yield ()
    for j in range(least, n + 1):
        for rest in partitions(n-j, j):
            yield (j, *rest)


def paths():
    # Parameters give numbers of internal vertices on the two paths.
    # Exchange the two common sites for odd paths or the roots for even paths.
    for a in range(21):
        for b in range(a, 21-a, 2):
            for cycles in partitions((20-a-b)//2):
                if a % 2:
                    yield [(0, 1, a), (12, 13, b)], cycles
                else:
                    if a:
                        yield [(0, 12, a), (1, 13, b)], cycles
                    yield [(0, 13, a), (1, 12, b)], cycles


def chart(arms, cycles):
    unused = [iter(range(2, 12)), iter(range(14, 24))]
    edges = []

    def path(i, j, length):
        for _ in range(length):
            v = next(unused[1-i//12])
            edges.append((i, v))
            i = v
        assert i//12 != j//12
        edges.append((i, j))

    for triple in arms:
        path(*triple)
    for k in cycles:
        v = next(unused[0])
        path(v, v, 2*k-1)
    assert len(edges) == 22 and not any(list(it) for it in unused)
    for side in range(2):
        root = 26 + side
        edges.extend((root, side*12+i) for i in range(12))
        for j in range(2):
            edges.extend([(root, 24+j), (24+j, side*12+j)])
    return ' '.join([str(len(edges))] + [f'{i} {j}' for i, j in edges])


def main():
    rows = [chart(*p) for p in paths()]
    assert len(rows) == 94
    with tempfile.TemporaryDirectory() as d:
        check = Path(d)/'nonedge'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                        str(Path(__file__).with_suffix('.cpp')), '-o', str(check)], check=True)
        result = subprocess.run([str(check)], input='\n'.join(rows), text=True,
                                stdout=subprocess.PIPE, check=True)
    counts = tuple(map(int, result.stdout.split()))
    print("bases, charts, singular charts, max nullity, lines, sum test, row test, covers")
    print(*counts)
    assert counts == (94, 11760879, 2304313, 6, 4257936, 284531, 7458, 0)


if __name__ == '__main__':
    main()
