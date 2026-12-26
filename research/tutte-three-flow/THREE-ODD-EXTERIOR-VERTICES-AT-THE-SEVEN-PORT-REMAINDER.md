# Three odd exterior vertices at the seven-port remainder

Keep the ordinary graph of the seven-port remainder Z intact in the globally least four-pole with two double owners and a common neighbor. Attach another exterior to its seven labels, exposing four root ports, and suppose the resulting cap is four-edge-connected. The exterior can have arbitrarily many ordinary vertices of even degree.

**Theorem.** If some root type fails and the exterior has at most three odd-degree ordinary vertices, it has exactly three. Every connectivity-preserving complete splitting of the even exterior vertices, reducing the odd ones to degree five, leaves a three-vertex path. Each end owns two root ports and two Z incidences. The middle owns the other three Z incidences. In the missing-pair graph of Z both end pairs and all three pairs within the middle triple are missing. Conversely these five absences on this path prevent both mixed root types while its third type extends.

Thus a single fully reduced exterior of any different shape guarantees full extension on the original exterior. Within the three-vertex budget, every test at minimum edge count that still fails reconstructs the common-neighbor configuration on a partition of the same seven labels.

The complete response of Z is described by the missing minority pairs M. There are at most nine, including in the two-cut case where exactly seven are missing. A four-edge-connected test with at most two added vertices has full root support by order minimality, since deleting the original three vertices gave Z. [Seven-port support and the two-vertex tests](THE-SEVEN-PORT-TENSOR-DETECTS-THE-ORDINARY-TWO-CUT.md).

Split at added vertices by Mader's theorem, preserving connectivity between the other vertices and retaining the four root incidences. Every flow lifts along the split paths. Even vertices can be eliminated and odd ones reduced to degree five, discarding loops. The number of odd exterior vertices is odd, since eleven boundary incidences contribute odd total parity. A missing type stays missing after any such reduction. Order minimality excludes one surviving odd vertex. [Splitting in a rooted cap](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md#preserving-the-marked-vertex).

With three surviving quintic vertices the new cap has the same ordinary order and edge count as the original minimum. Its ordinary graph is simple and two double port owners cannot be adjacent. Each of the new vertices owns at most two root ports, since three would give a cut of size at most three around it and the root. If s of the seven incidences go straight to the root and w wires join two Z incidences, then 11−2s−2w of the fifteen incidences at the new vertices go to Z or the root. Hence there are 2+s+w edges between the new vertices. Simplicity gives a path if s=w=0 and a triangle if s+w=1.

On a path with both ends double owners, opposite root signs at each end force the two Z signs there to agree. The compatible minority pairs are exactly the two end pairs and the three pairs in the middle triple. Each of the five assignments extends through the exterior path, since the two end equations then determine nonzero path currents. Equal root signs at each end have eighteen compatible pairs as verified below.

Every other possible path has root multiplicities 2,1,1 in some order. On a triangle with one wire the same holds because no two double owners can be adjacent. On a triangle with one straight incidence the root multiplicities are 1,1,1 or a permutation of 2,1,0. **Every root prescription in each of these other arrangements has at least ten compatible projective seven-types.** On a path, the residual ternary sums at its two ends must both be nonzero. On a triangle with residual sums totaling zero, those sums must include a zero. The three choices of starting current each determine all cycle currents, and every choice gives a zero exactly when the three residuals are equal and nonzero.

The verification numbers the added vertices 0, 1, 2. Group 3 is a straight incidence, and group 4 gives the two ends of a wire. The first positive root sign fixes global reversal. Both choices of majority sign are tested for each minority pair, and permuting the seven labels preserves the counts.

```python
from itertools import combinations

def compatible_counts(triangle, root_slots, straight=0, wires=0):
    slots = (3, 3, 3) if triangle else (4, 3, 4)
    old = [v for v in range(3) for _ in range(slots[v] - root_slots[v])]
    old += [3] * straight + [4] * (2 * wires)
    external = [v for v in range(3) for _ in range(root_slots[v])] + [3] * straight
    assert len(old) == 7 and len(external) == 4
    counts = set()
    for other_plus in range(1, 4):
        root = [1 if j in (0, other_plus) else -1 for j in range(4)]
        possible = set()
        for pair in combinations(range(7), 2):
            for majority in (-1, 1):
                signs = [majority * (-1 if j in pair else 1) for j in range(7)]
                if straight and signs[old.index(3)] != root[external.index(3)]:
                    continue
                if sum(x for x, v in zip(signs, old) if v == 4) != 0:
                    continue
                residual = [
                    (sum(x for x, group in zip(root, external) if group == v)
                     - sum(x for x, group in zip(signs, old) if group == v)) % 3
                    for v in range(3)
                ]
                if triangle:
                    works = 0 in residual
                else:
                    works = residual[0] != 0 and residual[2] != 0
                if works:
                    possible.add(pair)
        counts.add(len(possible))
    return counts

assert compatible_counts(False, (2, 0, 2)) == {5, 18}
assert compatible_counts(False, (1, 1, 2)) == {11, 15}
assert compatible_counts(False, (1, 2, 1)) == {12, 21}
assert compatible_counts(True, (1, 1, 2), wires=1) == {10}
assert compatible_counts(True, (1, 1, 1), straight=1) == {15}
assert compatible_counts(True, (0, 1, 2), straight=1) == {12, 18}
```

The ten compatible choices exceed the nine that M can exclude. This guarantees a physical trace of Z for every root type on every alternative reduced wiring, and its flow lifts to the entire exterior. Five odd exterior vertices are the next possible parity for a different irreducible test on an unchanged Z.
