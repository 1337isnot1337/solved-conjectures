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


core=[('A','u'),('u','M'),('M','w'),('w','B'),('A','v'),('B','v'),('v','T')]
ports=sorted(set(permutations('ABMTT')))
def ok(p,j):
    return all(((p[i] in 'AB')==(p[(i+1)%5] in 'AB'))==(i==j) for i in range(5))
c=n=0
for p,q in product((x for x in ports if ok(x,0)),(x for x in ports if ok(x,4))):
    c+=1
    ed=[]
    for k in ('Y','Z'):ed.extend((k+a,k+b) for a,b in core)
    # Slots Y_i at rim positions 2i. Z_i at 2i+1. Mark edge r1-r2 is
    # on the Y sector 0-1 and the Z sector 0-1 as well, shift Z index.
    q=q[4:]+q[:4]
    for i in range(5):ed.extend((('Y'+p[i],'r'+str(2*i)),('Z'+q[i],'r'+str(2*i+1))))
    for i in range(10):
        if i==1:ed.extend((('r1','e'),('e','f'),('f','r2')))
        else:ed.append(('r'+str(i),'r'+str((i+1)%10)))
    w=witness(adjof(ed))
    if w:n+=1
    else:print('survives',p,q)
print(c,n)
assert (c,n)==(36,36)
