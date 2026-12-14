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



ca=[('A','u'),('u','M'),('M','w'),('w','B')]
cb=ca+[('A','v'),('B','v'),('v','T'),('M','h'),('T','h'),('h','J')]
types=[(ca,'AABBM','M'),(cb,'ABJJT','T')]
F=[('I0','u'),('R0','u'),('R1','b'),('b','Q'),('Q','a'),('a','I1')]
G=[('I0','I2'),('I2','I1'),('R0','R2'),('R2','R1'),('I1','c'),('I0','C'),('R1','d'),('R0','D'),('D0','c'),('D0','d'),('D0','u'),('c','N'),('C','N'),('d','P'),('D','P'),('C','L'),('a','L'),('D','K'),('b','K'),('L','x'),('K','z'),('x','U'),('z','V')]
for core,ports,m in types:
    ans={}
    for port in sorted(set(permutations(ports))):
        if port[-1]!=m or any(port[i]==port[i+1] for i in range(3)):continue
        E=F+G+[('Y'+a,'Y'+b) for a,b in core]
        E+=[('Y'+t,b) for t,b in zip(port,'UNPV')]
        g=adjof(E)
        w=witness(g)
        assert w and len(w)==16,port
        print(''.join(port),len(w))
