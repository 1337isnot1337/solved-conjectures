from itertools import product
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_array
import numpy as np

words = list(product(range(4), repeat=4))
arcs = []
for pos, word in enumerate(words):
    axis = sum(word) % 4
    for step in (1, 2, 3):
        dest = list(word)
        dest[axis] = (dest[axis] + step) % 4
        arcs.append((pos, words.index(tuple(dest)), step))

constraints = [
    [a for a, (u, v, s) in enumerate(arcs) if (u if mode == 0 else v) == x]
    for mode in (0, 1)
    for x in range(256)
]
upper = [1] * 512
cost = np.random.default_rng(22).uniform(size=len(arcs))
for iteration in range(2000):
    row = [i for i, c in enumerate(constraints) for _ in c]
    col = [a for c in constraints for a in c]
    entries = coo_array(
        (
            np.ones(len(row)),
            (np.array(row, dtype="int32"), np.array(col, dtype="int32")),
        ),
        shape=(len(constraints), len(arcs)),
    ).tocsc()
    res = milp(
        cost,
        integrality=1,
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(entries, np.ones(len(constraints)), upper),
    )
    assert res.success, res.message
    succ = {u: (v, s) for (u, v, s), x in zip(arcs, res.x) if x > 0.5}
    seen = set()
    cycles = []
    for first in range(256):
        if first in seen:
            continue
        c = set()
        x = first
        while x not in c:
            c.add(x)
            x = succ[x][0]
        seen.update(c)
        cycles.append(c)
    if len(cycles) == 1:
        x = 0
        steps = []
        for i in range(256):
            x, s = succ[x]
            steps.append(str(s))
        print("".join(steps), flush=True)
        break
    for c in cycles:
        constraints.append(
            [a for a, (u, v, s) in enumerate(arcs) if u in c and v not in c]
        )
        upper.append(np.inf)
    print(iteration, [len(c) for c in cycles], flush=True)
