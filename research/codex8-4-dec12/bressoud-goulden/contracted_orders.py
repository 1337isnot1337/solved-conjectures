"""Clean transcription of the temporary signed-score DP. Exploratory only."""
from collections import Counter


def scores(matrix):
    """Count orders by the signed weight from earlier to later entries."""
    n = len(matrix)
    assert all(matrix[i][j] == -matrix[j][i] for i in range(n) for j in range(n))
    table = [Counter({0: 1})]
    for vertices in range(1, 1 << n):
        row = Counter()
        for i in range(n):
            if vertices & (1 << i):
                rest = vertices ^ (1 << i)
                shift = sum(x for j, x in enumerate(matrix[i]) if rest & (1 << j))
                for k, count in table[rest].items():
                    row[k + shift] += count
        table.append(row)
    return table[-1]


if __name__ == "__main__":
    contracted = [[0, 0, 2], [0, 0, 1], [-2, -1, 0]]
    assert scores(contracted) == {-3: 2, -1: 1, 1: 1, 3: 2}
    incomplete = [[0, -1, 1, 0], [1, 0, 0, 1], [-1, 0, 0, 1], [0, -1, -1, 0]]
    assert scores(incomplete) == {-4: 1, -2: 8, 0: 6, 2: 8, 4: 1}
    for matrix in [contracted, incomplete]:
        print(sorted(scores(matrix).items()))
