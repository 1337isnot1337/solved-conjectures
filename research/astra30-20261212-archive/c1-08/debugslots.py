import check_slots as s
from itertools import combinations,pairwise
import traceback

def report(word,n,m,edges):
    try:s0(word,n,m,edges)
    except AssertionError:
        tb=__import__('sys')._getframe(1)
        for key in ['colors','rounds','jobs','p','base','distinguished','left','right','free']:
            print(key,tb.f_locals.get(key))
        print(word)
        for x,y in combinations(range(n),2):
            p=[u for u in word if u in (x,y)]
            if all(i!=j for i,j in pairwise(p)) != ((x,y) in edges):
                print(x,y,(x,y) in edges,p)
        raise

s0=s.verify;s.verify=report
rng=s.Random(1451)
stats=s.Counter()
for k in range(3,9):
 for _ in range(70):
    s.mixed(s.make_colors(*([2*k+1]*3)),3*k+1,rng,stats,'cycles')
print(stats)
