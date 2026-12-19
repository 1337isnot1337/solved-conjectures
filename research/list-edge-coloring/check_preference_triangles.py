"""Internal cross-check of the directed triangle step for small parallel bundles."""
from itertools import permutations, product

def run():
    total = no_sink = 0
    for size in product((1, 2), repeat=3):
        bundles = [[(i,j) for j in range(s)] for i,s in enumerate(size)]
        edges = sum(bundles, [])
        stars = [bundles[i-1]+bundles[i] for i in range(3)]
        for ranks in product(*(permutations(star) for star in stars)):
            total += 1
            arc = {(e,f) for order in ranks for j,e in enumerate(order) for f in order[:j]}
            if any(all(x==e or (x,e) in arc for x in edges) for e in edges):
                continue
            no_sink += 1
            strict = {(a,b) for a,b in arc if (b,a) not in arc}
            assert any((a,b) in strict and (b,c) in strict and (c,a) in strict
                       for i,j,k in ((0,1,2),(0,2,1))
                       for a,b,c in product(bundles[i],bundles[j],bundles[k]))
    print(total,"preference systems,",no_sink,"without a kernel, all with a one-way transversal triangle")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    run()
