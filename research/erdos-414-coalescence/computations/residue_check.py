from math import gcd, isqrt, prod
from collections import deque
from functools import cache

@cache
def factors(n):
    answer = {}
    k = 2
    while k*k <= n:
        while n%k == 0:
            n //= k
            answer[k] = answer.get(k,0) + 1
        k += 1
    if n > 1: answer[n] = 1
    return answer

def modulus(m, r):
    g = b = 1
    for p,e in factors(m).items():
        f = 0
        while f < e and r%(p**(f+1)) == 0: f += 1
        if f < e: g *= p**f; b *= f+1
    has_square = any((g*x*x-r)%m == 0 for x in range(m))
    return gcd(m,2*b), gcd(m,b if has_square else 2*b)

def closure(graph,start):
    seen = {start}; todo = deque([start])
    while todo:
        r = todo.popleft()
        for v in graph[r]:
            if v not in seen:
                seen.add(v); todo.append(v)
    return seen

upper = 50000
divisors = [0]*(upper+1)
for d in range(1,upper+1):
    for n in range(d,upper+1,d): divisors[n] += 1
for m in range(1,97):
    bounds = [modulus(m,r) for r in range(m)]
    assert all(divisors[n]%bounds[n%m][1]==0 for n in range(1,upper+1))
    graphs = [[range(r%d,m,d) for r,ds in enumerate(bounds) for d in [ds[i]]] for i in range(2)]
    for r in range(m):
        reach = closure(graphs[0],r)
        expected = {v for v in range(m) if (v-r)%gcd(m,2)==0 and (m%4 or r%4!=2 or v%4==2)}
        assert reach==expected, (m,r,reach^expected)
        assert len(closure(graphs[1],r))==m
print(f'All ordinary and full reachability sets agreed for moduli 1–96. All {upper} divisor increments were allowed for every modulus.')
