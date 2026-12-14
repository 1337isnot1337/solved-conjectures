from collections import Counter
from itertools import combinations, product

# Points 0..6, lines 7..13; cyclic Fano difference set {0,1,3}.
heawood = [(i, 7 + (i+d)%7) for i in range(7) for d in (0,1,3)]
assert heawood[0] == (0,7)
edges = heawood + [heawood[0]]
root = (0,7)
other = [[j for j,edge in enumerate(edges) if v in edge and j != 0] for v in root]

def exact_powers(a):
    n = len(a)
    found = set()
    def dfs(s, v, seen, d):
        for w in a[v]:
            if w == s:
                if d in (4,8,16):
                    found.add(d)
            elif w > s and not (seen >> w & 1) and d < 16:
                dfs(s,w,seen | 1<<w,d+1)
    for s in range(n):
        dfs(s,s,1<<s,1)
    return tuple(sorted(found))

def cut_sign(sign):
    color={0:0}
    q=[0]
    for v in q:
        for j,(x,y) in enumerate(edges):
            if v not in (x,y):
                continue
            w=x+y-v
            c=color[v]^sign[j]
            if w not in color:
                color[w]=c
                q.append(w)
            elif color[w]!=c:
                return False
    return len(color)==14

tot=Counter()
examples=[]
for other0, other1 in product(*other):
    choice=({0,other0},{0,other1})
    for marked in combinations(range(22),2):
        def leaf(j,v):
            return int(v in root and j not in choice[root.index(v)])
        sign = [ (leaf(j,x)+leaf(j,y)+(j in marked))%2 for j,(x,y) in enumerate(edges)]
        if not cut_sign(sign):
            continue
        a=[[] for _ in range(22)]
        def add(x,y):
            assert x != y and y not in a[x], (choice, marked, (x,y))
            a[x].append(y)
            a[y].append(x)
        # label 14,15 as extra leaves and 16,17 as singleton centers.
        for k,v in enumerate(root):
            add(v,16+k)
            add(16+k,14+k)
        n=18
        for j,(x,y) in enumerate(edges):
            x=(14+root.index(x)) if leaf(j,x) else x
            y=(14+root.index(y)) if leaf(j,y) else y
            if j in marked:
                add(x,n)
                add(n,n+1)
                add(n+1,y)
                n+=2
            else:
                if y in a[x]:
                    break
                add(x,y)
        else:
            assert n==22 and Counter(map(len,a))=={2:6,3:16}
            powers=exact_powers(a)
            b=(len({0,21}&set(marked)),powers)
            tot[b]+=1
            examples.append((other0,other1,marked,powers))
assert tot == { (0, (8, 16)): 8, (1, (8, 16)): 8 }
print('Checked 16 signed simple Heawood expansions; all have an 8- and a 16-cycle.')
