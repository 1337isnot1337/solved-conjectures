from collections import Counter
from itertools import product
def eq(s):return min(tuple(sorted((x+y)%7 for x in s)) for y in range(7))
a=Counter(eq((x,y,z)) for x,y,z in product([-1,0],[0,1],[1,2]))
b=Counter(eq((0,1,z)) for z in range(7))
print(a,b);a.subtract(b);print(a)
