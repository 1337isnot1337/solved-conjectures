"""Direct checks of the hyperplane construction. Standard library."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb


def require(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def subsets(items, cap):
    for i in range(min(cap, len(items))+1):
        yield from combinations(items, i)


def minors(w):
    for j in range(len(w)):
        yield w[:j]+w[j+1:]


def compressed(count, degree, variables):
    layer = sorted(combinations_with_replacement(variables, degree), key=lambda w: w[::-1])
    require(0 <= count <= len(layer), count, degree)
    return set(layer[:count])


def fibre(d, k, level):
    # Colex on squarefree sets, implemented using binary masks.
    faces = set()
    for j in range(level+1):
        layer = sorted(combinations(range(k), j), key=lambda w: sum(2**i for i in w))
        faces.update(layer[:sum(len(w) == j for w in d)])
    require(len(d) == len(faces) and all(x in faces for w in faces for x in minors(w)))
    words = {()}
    if (0, 1) in faces:
        for j in range(1, level+1):
            words.update(w for w in combinations_with_replacement(range(k), j)
                         if tuple(sorted(set(w))) in faces)
        words.remove((1,)*level)
    else:
        for j in range(1, level+1):
            words.update((i,)*j for i in range(2, k))
            words.add((0,)*(j-1)+(1,))
            if j < level:
                words.add((0,)*j)
    expected = [1] + [sum(comb(j-1, len(w)-1) for w in d if w and len(w) <= j)
                      for j in range(1, level+1)]
    expected[-1] -= 1
    require([sum(len(w) == j for w in words) for j in range(level+1)] == expected)
    require(all(x in words for w in words for x in minors(w)))
    require({x for w in words for x in minors(w)} == {w for w in words if len(w) < level})
    return words


def check(a, m, k, independent):
    # The hyperplane has m columns, the exterior has k.
    r = a+1
    core = range(k, k+m)
    require(m > ((a+2)**2//4)*(a-1))
    require(all(independent(u) for u in subsets(core, a)))
    require(not any(independent(u) for u in combinations(core, r)))
    require(all(independent((e,)+u) for e in range(k) for u in combinations(core, a)))

    face_counts = Counter()
    ideals = {}
    for j in subsets(range(k), r):
        if not independent(j):
            continue
        q = min(a, r-len(j))
        f = Counter(len(u) for u in subsets(core, q) if independent(j+u))
        face_counts.update({i+len(j): b for i, b in f.items()})
        ideal = set()
        for i in range(q+1):
            g = sum((-1)**(i-l) * comb(a+1-l, i-l) * f[l] for l in range(i+1))
            ideal |= compressed(g, i, range(k, k+m-a-1))
        require(all(v in ideal for u in ideal for v in minors(u)))
        require(all(ideal <= ideals[j0] for j0 in minors(j)))
        ideals[j] = ideal

    # Direct count without grouping by the outside set.
    direct = Counter(len(w) for w in subsets(range(k+m), r) if independent(w))
    require(face_counts == direct)
    h = [sum((-1)**(i-j)*comb(r-j, i-j)*direct[j] for j in range(i+1))
         for i in range(r+1)]
    total = set()
    cache = {}
    for v in ideals[()]:
        d = frozenset(j for j, ideal in ideals.items() if v in ideal)
        level = r-len(v)
        key = d, level
        if key not in cache:
            cache[key] = fibre(d, k, level)
        total.update(w+v for w in cache[key])
    require([sum(len(w) == j for w in total) for j in range(r+1)] == h)
    require({v for w in total for v in minors(w)} == {w for w in total if len(w) < r})
    return len(total), len(cache)


def vector_test(a, m, outside):
    # Distinct rational-normal-curve points in a hyperplane of a space over GF(31).
    p = 31
    vectors = [tuple(u)+(1,) for u in outside]
    vectors += [tuple(pow(x, j, p) for j in range(a))+(0,) for x in range(m)]

    def independent(w):
        pivots = {}
        for i in w:
            v = list(vectors[i])
            for j in range(a+1):
                if not v[j]:
                    continue
                if j not in pivots:
                    pivots[j] = [x*pow(v[j], -1, p) % p for x in v]
                    break
                v = [(x-v[j]*y) % p for x, y in zip(v, pivots[j])]
            else:
                return False
        return True

    return check(a, m, len(outside), independent)


if __name__ == "__main__":
    cases = []
    for a, m in [(2, 5), (3, 13), (4, 28)]:
        for k in (2, 5):
            for bound in sorted({1, 2, min(k, a+1)}):
                # Truncations of U(a,m) plus U(bound,k), with bound clipped to k.
                cases.append(check(a, m, k, lambda w: sum(i < k for i in w) <= bound
                                   and sum(i >= k for i in w) <= a))
    cases.append(vector_test(2, 5, [(0, 0), (1, 0), (1, 1), (2, 2), (0, 0)]))
    cases.append(vector_test(3, 13, [(0, 0, 0), (1, 0, 0), (0, 0, 0), (1, 1, 1),
                                    (1, 2, 4), (2, 1, 3)]))
    print(len(cases), "matroids,", sum(x for x, _ in cases), "monomials,",
          sum(y for _, y in cases), "fibre checks passed.")
