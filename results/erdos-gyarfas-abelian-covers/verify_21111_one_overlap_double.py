from itertools import permutations,product
def adjof(edges):
    adj={}
    for a,b in edges:
        if b in adj.get(a,()):return None
        adj.setdefault(a,set()).add(b);adj.setdefault(b,set()).add(a)
    return adj
def witness(adj):
    def go(v,p):
        for w in sorted(adj[v]):
            if w==p[0] and len(p) in (4,8,16):return p
            if w>p[0] and w not in p and len(p)<16:
                q=go(w,p+[w])
                if q:return q
    for a in sorted(adj):
        p=go(a,[a])
        if p:return p
    return None



from collections import Counter
from itertools import combinations,combinations_with_replacement
A0=[('A','u'),('u','M'),('M','w'),('w','B')]
A1=A0+[('A','v'),('B','v'),('v','T')]
A2=A1+[('M','h'),('T','h'),('h','J')]
modules=[(A0,'AABBM','M'),(A1,'ABMTT','AB'),(A2,'ABJJT','T')]
def seam_opts(core,sites,minor,k,mark):
    for pp in combinations(range(5),k):
       for leaves in product('ab',repeat=k):
         if leaves.count('a')>2 or leaves.count('b')>2:continue
         pairs=[(sites[i],b) for i,b in zip(pp,leaves)]
         for m in (range(k) if mark else [-1]):
            sup=core+[('a','s'),('b','s')]
            for i,(x,y) in enumerate(pairs):
                sup += [(x,'e'),('e','f'),('f',y)] if i==m else [(x,y)]
            g=adjof(sup)
            if not g or witness(g):continue
            signs={(x in minor)^(y=='b')^(i==m) for i,(x,y) in enumerate(pairs)}
            if len(signs)>1:continue
            options=[]
            for j,(a,b) in enumerate(pairs):
                if mark and j==m:continue
                p=''.join(x for i,x in enumerate(sites) if i not in pp or i==pp[j])
                oldleaf_count=2-leaves.count(b)+1
                opt=(a in minor,oldleaf_count,p)
                options.append(opt)
            yield tuple(pairs),m,tuple(options)

lit=[{(('A','B'),False),(('A','M'),True),(('B','M'),True)},
     {(('A','T'),True),(('B','T'),True),(('M','T'),False)},
     {(('J','T'),True)}]
hidden=[
    {('A','A',True),('A','B',True),('A','M',False),('B','A',True),('B','B',True),('B','M',False),('M','A',False),('M','B',False)},
    {('A','T',False),('B','T',False),('M','T',True),('T','A',False),('T','B',False),('T','M',True),('T','T',True)},
    {('A','J',True),('B','J',True),('J','A',True),('J','B',True),('J','J',True),('J','T',False),('T','J',False)}
]
for i,(g,p,l) in enumerate(modules):
    L={(tuple(sorted(x for x,_ in pair)),pair[0][1]!=pair[1][1]) for pair,m,_ in seam_opts(g,p,l,2,False)}
    H={(pair[m][0],pair[1-m][0],pair[0][1]!=pair[1][1]) for pair,m,_ in seam_opts(g,p,l,2,True)}
    assert L==lit[i],(i,L)
    assert H==hidden[i],(i,H)
    print(i,len(L),len(H))
