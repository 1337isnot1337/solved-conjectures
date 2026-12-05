# Higher gap-prime precision removes two possible terminal repetitions

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). The [nine-template transition graph](four-prime-template-nine-transition-graph.md) forces any infinite prime-producing chain in that library to settle on one of labels 0,1,2,5. Exact higher-precision tests now remove labels 1 and 2. Nothing here asserts that either remaining template repeats on an integer seed.

Let p divide a gap and E=v_p(dhc). For k repeats one can check all initial residues modulo p^(1+kE). An intermediate quotient t(t+a)/b, with e=v_p(b), consumes at most e digits: check that t+a is divisible by p^e for a unit input t, divide the product by p^e, and multiply by the inverse of b/p^e at the reduced precision. Keep only unit intermediate products. The remaining digit suffices for the last unit test. This procedure is exact for the relaxed local conditions that the candidates are p-adically integral and every intermediate product is a unit. Those conditions are necessary for a genuine prime-producing chain from seed ≥1000 for the primes used to exclude repeats below. A gap prime cannot divide the starting seed of its template, and all new primes exceed the seed. In the following computations, the depth-k counts refer to the modulus p^(1+kE), which changes with k.

| Template | Prime | E | Successive counts |
| --- | ---: | ---: | --- |
| 1=(5,381,285109) | 5 | 1 | 6,10,0 |
| 2=(27,245,5443) | 3 | 3 | 2,0 |
| 2=(27,245,5443) | 5 | 1 | 6,0 |
| 0=(3,53,1347) | 3 | 2 | 8,32,128,512 |
| 5=(5,629,55005) | 5 | 2 | 16,64,256,1024 |

In particular no chain can use label 1 three times in succession or label 2 twice. At depth two the surviving label-1 starts modulo 125 are 8,12,33,37,58,62,83,87,108,112; none of their five lifts survives depth three.

The two nonzero-count rows have a local explanation rather than evidence of a prime orbit. In those rows p divides both d and c, and −h is a nonzero square mod p; the [four inverse branches](four-prime-nested-local-contraction.md) ensure exact counts (p−1)·4^k with the one final unit digit retained. They show why simply raising the precision at these particular primes cannot finish the exclusion. For label 0 at 53 and 449, exploratory exact counts through depth four were respectively (204,1224,7344,44064) and (896,1792,3584,7168); no other tested gap prime emptied for label 5 through the depths searched. Good-prime constraints, other gap-prime dynamics, and exceptional integer orbits remain open.

## Small exhaustive certificates

~~~python
def test(t,p,gaps,k):
    d,h,c = gaps
    stages = [(d,1),(h,d),(c,h),(1,c)]
    data = []
    for a,b in stages:
        v = 1
        while b % p == 0:
            b //= p
            v *= p
        data.append((a,b,v))
    m = p
    for _,_,v in data:
        m *= v**k
    if t%p == 0:
        return False
    for _ in range(k):
        for a,b,v in data:
            if (t+a)%v:
                return False
            m //= v
            t = (t*(t+a)//v)*pow(b,-1,m)%m
            if t%p == 0:
                return False
    return True

for d,h,c,p,E,counts in [
    (5,381,285109,5,1,[6,10,0]),
    (27,245,5443,3,3,[2,0]),
    (27,245,5443,5,1,[6,0]),
    (3,53,1347,3,2,[8,32,128,512]),
    (5,629,55005,5,2,[16,64,256,1024]),
]:
    assert [sum(test(t,p,(d,h,c),k) for t in range(p**(1+k*E)))
            for k in range(1,len(counts)+1)] == counts
~~~

Combining with acyclicity of strict switches, infinitely many steps in this fixed nine-template library would require infinitely repeating 0 or 5. This is a reduction for that library, not a resolution of the full #313.
