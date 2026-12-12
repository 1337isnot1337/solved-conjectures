import itertools as I
from collections import Counter
def fromstr(text):
    return [tuple(map(int,line.split())) for line in text.strip().split('|')]
g=fromstr('11 7 6 8 | 5 8 9 10 | 9 4 5 7 | 7 9 8 11 | 8 10 2 11 | 1 11 6 2 | 0 9 5 10 | 10 0 3 2 | 4 1 3 0 | 2 3 1 6 | 7 4 1 6 | 0 5 4 3')
c=(4,3,2,1,4,1,3,0,2,0,2,3)
def bad(g,t):
    return tuple(i for i,a in enumerate(g) if 1 not in Counter(t[j] for j in a).values())
def partitions(n):
    if n==1: yield ((0,),);return
    for x in partitions(n-1):
        for i in range(len(x)):
            yield x[:i]+(x[i]+(n-1,),)+x[i+1:]
        yield x+((n-1,),)
def shapes(P):
    return tuple(sorted(map(len,P),reverse=True))
def color(g,assign,partition,one=True):
    pals = {i:group for group in partition for i in group}
    order=sorted(range(len(g)),key=lambda i:(len(pals[assign[i]]),i))
    t=[-1]*len(g)
    def dfs(idx):
        if idx==len(g):
            yield tuple(t)
            return
        i=order[idx]
        forb={t[j] for j in g[i]}
        for a in pals[assign[i]]:
            if a in forb:continue
            t[i]=a
            if all(-1 in (u:=[t[k] for k in g[j]]) or 1 in Counter(u).values() for j in g[i]):
                yield from dfs(idx+1)
            t[i]=-1
    return dfs(0)
if __name__=='__main__':
    print('defect',bad(g,c))
    for part in partitions(5):
        if shapes(part) not in [(2,2,1),(3,1,1),(2,1,1,1)]:continue
        z=next(color(g,c,part),None)
        if z:print(part, z)
