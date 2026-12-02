from math import isqrt
def nextprime(n):
    candidate = n + 1
    if candidate % 2 == 0:
        candidate += 1
    while any(candidate % div == 0 for div in range(3, isqrt(candidate) + 1, 2)):
        candidate += 2
    return candidate

used = set()
minimum = None
for d in range(50, 551):
    first = d**4
    length = (d + 1)**4 - first
    for i in range(10):
        a = first + length*i//10
        b = first + length*(i+1)//10
        low = b//(d+1)
        high = a//d
        p = nextprime(low)
        while p in used:
            p = nextprime(p)
        assert p <= high and d < p
        assert d*p <= a <= b < (d+1)*p
        used.add(p)
        slack = high - p
        minimum = slack if minimum is None else min(minimum, slack)
print(f'{len(used)} verified cells, d = 50 through 550, minimum prime-selection margin {minimum}')
