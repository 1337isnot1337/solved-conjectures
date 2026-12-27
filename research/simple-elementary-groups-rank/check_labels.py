"""Random test of the label calculus in Section 3 on a finite chain of levels.

It checks formulas (1) and (3), the commutator identity and the conjugation claim
in Proposition 5(2). It uses H = Alt(5) on 5 points, o = 0, U = the stabiliser of 0,
and 3 levels. It says nothing about the topology, the dense order or the limit.
"""
import itertools, random

random.seed(1)
Z = range(5)
def mul(p, q): return tuple(p[q[x]] for x in Z)
def inv(p): return tuple(sorted(Z, key=lambda x: p[x]))
def even(p): return sum(p[i] > p[j] for i in Z for j in Z if i < j) % 2 == 0
H = [p for p in itertools.permutations(Z) if even(p)]
E = tuple(Z)
LEV = 3                                      # levels 0 < 1 < 2
OMEGA = list(itertools.product(Z, repeat=LEV))          # z[l] is the value at level l
INDEX = [(l, s) for l in range(LEV) for s in itertools.product(Z, repeat=LEV - 1 - l)]

def act(g, z):                               # (gz)_l = g(l, z|l) z_l
    return tuple(g[(l, z[l + 1:])][z[l]] for l in range(LEV))
def act_index(g, i):
    l, s = i
    return (l, tuple(g[(l + 1 + k, s[k + 1:])][s[k]] for k in range(len(s))))
def rand(levels=range(LEV)): return {i: random.choice(H) if i[0] in levels else E for i in INDEX}
def labels(perm):                            # recover the labels from the permutation of OMEGA
    out = {}
    for l, s in INDEX:
        out[(l, s)] = tuple(perm[(0,) * l + (x,) + s][l] for x in Z)
    return out
def as_perm(g): return {z: act(g, z) for z in OMEGA}
def comp(p, q): return {z: p[q[z]] for z in OMEGA}
def pinv(p): return {v: k for k, v in p.items()}
def single(i, h): return {j: h if j == i else E for j in INDEX}

n = 0
for _ in range(150):
    g, h, w = rand(), rand(), rand()
    pg, ph, pw = map(as_perm, (g, h, w))
    assert len(set(pg.values())) == len(OMEGA)
    gh, gi = labels(comp(pg, ph)), labels(pinv(pg))
    assert as_perm(gh) == comp(pg, ph)
    for i in INDEX:
        assert gh[i] == mul(g[act_index(h, i)], h[i])                       # (1)
        assert gi[i] == inv(g[act_index(gi, i)])                            # (1)
    c = labels(comp(comp(pg, pw), pinv(pg)))
    for j in INDEX:
        i = act_index(gi, j)
        assert c[j] == mul(mul(g[act_index(w, i)], w[i]), inv(g[i]))        # (3)
    # commutator identity
    i = random.choice([i for i in INDEX if i[0] < LEV - 1])
    if act_index(g, i) != i:
        a, b = as_perm(single(i, random.choice(H))), as_perm(single(i, random.choice(H)))
        com = lambda x, y: comp(comp(x, y), comp(pinv(x), pinv(y)))
        assert com(com(pg, a), b) == com(pinv(a), b)
        n += 1
    # conjugation by an element with labels only above the level of k
    k = random.choice(INDEX)
    t = rand(range(k[0] + 1, LEV)); pt = as_perm(t); x = random.choice(H)
    assert comp(comp(pt, as_perm(single(k, x))), pinv(pt)) == as_perm(single(act_index(t, k), x))
print("150 random rounds passed,", n, "with a commutator test")
