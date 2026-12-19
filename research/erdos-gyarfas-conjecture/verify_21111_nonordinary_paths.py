from itertools import combinations
base=[('A','o'),('o','B'),('A','v'),('B','e'),('e','f'),('f','v'),('v','T'),('T','s'),('s','W')]
def analyze(extra,sites):
    adj={}
    for u,v in base+extra:adj.setdefault(u,set()).add(v);adj.setdefault(v,set()).add(u)
    def pm(s):
        if not s:return True
        x=next(iter(s))
        return any(pm(s-{x,y}) for y in adj[x]&s)
    for a,b in combinations(sites,2):
        ret={}
        def go(x,p):
            if x==b:
                n=len(p)-1
                ret[n]=ret.get(n,False) or pm(set(adj)-set(p))
                return
            for y in adj[x]-set(p):go(y,p+[y])
        go(a,[a]);print(a+b, sorted(ret.items()))
for ab, extra, sites in [('AW',[('A','z'),('W','z'),('z','X')],'BTWX'),('BT',[('B','z'),('T','z'),('z','X')],'AWX'),('AW+TX',[('A','z'),('W','z'),('z','X'),('T','p'),('X','p'),('p','Y')],'BWXY'),('BT+WX',[('B','z'),('T','z'),('z','X'),('W','p'),('X','p'),('p','Y')],'AWXY')]:
    print(ab);analyze(extra,sites)
