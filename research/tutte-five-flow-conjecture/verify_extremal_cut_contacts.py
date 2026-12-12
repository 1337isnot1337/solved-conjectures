"""Replay maximum-cut contact switches starting from four odd circuits."""

from verify_ternary_quartet_restoration import girth


def site(group, offset):
    return 9*(group % 4) + offset % 9


def contacts(edges, sign):
    defects = [(u, v) for u, v in edges if sign[u] == sign[v]]
    assert len(defects) == 4
    marked = {u for edge in defects for u in edge}
    assert len(marked) == 8
    joining = {(u, v) for u, v in edges if u in marked and v in marked and sign[u] != sign[v]}
    assert len({u for edge in joining for u in edge}) == 2*len(joining)
    return joining


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    cycles = [(site(g, i), site(g, i+1)) for g in range(4) for i in range(9)]
    links = [(site(g, 8), site(g+1, 0)) for g in range(4)]
    rest = [(2, 19), (4, 11), (6, 21), (10, 25), (12, 7), (14, 1), (16, 23),
            (20, 31), (22, 29), (24, 33), (28, 3), (30, 13), (32, 15), (34, 5)]
    edges = cycles + links + rest
    assert girth(36, edges) >= 6
    assert {v: sum(v in edge for edge in edges) for v in range(36)} == dict.fromkeys(range(36), 3)
    sign = [(-1)**(i+g) for g in range(4) for i in range(9)]
    assert contacts(edges, sign) == set(links)
    for u, v in links:
        switched = sign.copy()
        switched[u] *= -1
        switched[v] *= -1
        assert len(contacts(edges, switched)) == 2
    print("The four disjoint odd cycles force four defects. Every single switch keeps "
          "this maximum cut size and lowers four contacts to two at physical girth six or more.")
