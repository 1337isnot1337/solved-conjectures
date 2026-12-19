"""Exact finite tests for reverse-echelon kernels and the sharpness example."""
from itertools import product, combinations
from random import Random

def prefix(v, width):
    return v & ((1 << width) - 1)

def span(basis):
    out = {0}
    for v in basis:
        out |= {u ^ v for u in out}
    return out

def key(a,b):
    for j in range(2, max(a,b).bit_length()+1):
        u,v = prefix(a,j), prefix(b,j)
        if u and v and u != v:
            lines = {prefix(a,j-1), prefix(b,j-1), prefix(a^b,j-1)} - {0}
            assert len(lines) == 1
            return j, lines.pop()
    raise AssertionError((a,b))

def mask_builder(m, preferred):
    rows = {}
    kept = []
    for j in range(m, 0, -1):
        if j not in preferred or j in rows:
            continue
        kept.append(j)
        for v in preferred[j]:
            assert v < 1 << (j-1)
            while v and v.bit_length() in rows:
                v ^= rows[v.bit_length()]
            if v:
                p = v.bit_length()
                assert p < j
                rows[p] = v
    def fill(i):
        x = 1 << (i-1)
        for p, v in sorted(rows.items()):
            if ((v ^ (1 << (p-1))) & x).bit_count() % 2:
                x |= 1 << (p-1)
        return x
    return kept, [fill(i) for i in kept]

def check(m, preferred):
    J, B = mask_builder(m, preferred)
    assert len(preferred) <= sum(1+len(preferred[j]) for j in J)
    assert {(v & -v).bit_length() for v in B} == set(J)
    for v in B:
        for j in J:
            assert all((v & L).bit_count() % 2 == 0 for L in preferred[j])
    W = span(B)
    for a,b in combinations(W-{0},2):
        j,u=key(a,b)
        assert j in J
        assert all((u & L).bit_count() % 2 == 0 for L in preferred[j])

def check_sharpness(m, k, phases):
    later={}
    for j,c in enumerate(phases,1):
        prev=[i for i in range(1,j) if phases[i-1] == c][-k:]
        later[j]=sum(1 << (i-1) for i in prev)
    allspaces={frozenset(span(B)) for d in range(m+1)
               for B in combinations(range(1,1<<m),d)}
    t=0
    for W in allspaces:
        d=len(W).bit_length()-1
        bits={phases[j-1] ^ bool(later[j]&u)
              for a,b in combinations(W-{0},2) for j,u in [key(a,b)]}
        for c in range(2):
            if bits <= {c}:
                assert d <= (phases.count(c)+k)//(k+1)+k+1
                if phases.count(c) in (0,m):
                    assert d <= max((phases.count(c)+k)//(k+1),k+1)
            t+=1
    return t

def main():
    ex=0
    for opts in product(*[[None, *range(1<<(j-1))] for j in range(1,6)]):
        check(5,{j:[v] for j,v in enumerate(opts,1) if v is not None})
        ex+=1
    rng=Random(564)
    for _ in range(400):
        m=12
        check(m,{j:[rng.randrange(1<<(j-1)) for _ in range(rng.randrange(5))]
                 for j in range(1,m+1) if rng.randrange(2)})
    sharp=sum(check_sharpness(4,k,phases) for k in range(1,4)
              for phases in product(range(2),repeat=4))
    print('exhaustive scalar-mask cases:',ex)
    print('varied-rank seeded cases: 400')
    print('sharpness space/color cases:', sharp)

if __name__=='__main__':
    main()
