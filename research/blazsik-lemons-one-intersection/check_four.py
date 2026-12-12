"""Finite cross-check of the normalized four-part matching argument."""
from itertools import combinations, product


def agree(x, y):
    return sum(a == b for a, b in zip(x, y))


def pairs_for(words):
    odd = {w[:3] for w in words if w[3] == "d"}
    other = {w[:3] for w in words if w[3] != "d"}
    nonzero = other - {"000"}
    if "111" in odd or len(nonzero) >= 2:
        assert odd <= {"001", "010", "100", "111"}
        chosen = next(iter(other)) if len(other) == 1 else "000"
        different = int(chosen[0] != chosen[1])
        pairs = [((0,str(b)),(1,str(b ^ different))) for b in range(2)]
        # Unpaired odd words have A xor B = 1 xor different, so C = different.
        pairs.append(((2,str(different)), (3,"d")))
        if len(other) >= 2:
            (end,) = {w[3] for w in words if w[3] != "d"}
            pairs.append(((2,str(1 ^ different)), (3,end)))
        return pairs
    pairs = [((3,"d"),(0,"0")), ((1,"0"),(2,"0"))]
    if nonzero:
        (triple,) = nonzero
        pairs.append(tuple((i,"1") for i in range(3) if triple[i]=="1"))
    return pairs


def check_core():
    units = ["100d","010d","001d"]
    options = []
    for t in product("0123","0123","0123","def"):
        w = "".join(t)
        if w in units or any(agree(u,w)==1 for u in units):
            continue
        if w[3]=="d":
            assert w.count("0")>=2 or w=="111d"
        elif set(w[:3]).isdisjoint("01"):
            continue
        else:
            assert w[:3] in {"000","110","101","011"}
        options.append(w)
    def visit(core, rest):
        pairs = pairs_for(core)
        assert len(set(p for pair in pairs for p in pair)) == 2 * len(pairs)
        for w in core:
            assert any(w[a] == x and w[b] == y for (a,x),(b,y) in pairs)
        total = 1
        for j,w in enumerate(rest):
            total += visit(core+[w], [v for v in rest[j+1:] if agree(v,w)!=1])
        return total
    return visit(units, options)


def perfect(v):
    if not v:
        yield []
        return
    for j in range(1,len(v)):
        for m in perfect(v[1:j]+v[j+1:]):
            yield m + [(v[0],v[j])]


def six():
    edges = list(map(set,"abch abdg abef acde bcdf bceg bdeh".split()))
    assert all(len(e & f)!=1 for e,f in combinations(edges,2))
    assert all(len(e & set("fgh"))<=1 for e in edges)
    sizes = [sum(any({x,y} <= e for x,y in m) for e in edges) for m in perfect("abcdefgh")]
    assert len(sizes)==105 and max(sizes)<len(edges)
    return len(sizes), max(sizes)


if __name__ == "__main__":
    print("Compatible normalized cores checked", check_core())
    print("Perfect matchings checked and most six-part edges hit",six())
