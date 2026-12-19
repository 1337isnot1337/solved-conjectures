from itertools import permutations,product
core=[('A','u'),('u','M'),('M','w'),('w','B'),('A','v'),('B','v'),('v','T')]
paths={5:"YA Yu YM Yw YB Yv YT y2 y1 ZA Zu ZM z10 z11 y5 y4",9:"YA Yu YM Yw YB Yv YT y10 y11 e f z11 z10 ZT y3 y4"}
for k in (3,5,7,9,11):
    t=set()
    for p in set(permutations("ABMTT")):
        if set(p[0]+p[4])!={"M","T"} or not all((a in 'AB')!=(b in 'AB') for a,b in zip(p,p[1:])):continue
        j=(k-1)//2-1
        if p[j] in 'AB' and p[(j+1)%5]==p[(j-1)%5]=='T':t.add("".join(p))
    assert t=={5:{"TATBM","TBTAM"},9:{"MATBT","MBTAT"}}.get(k,set()),(k,t)
    for p,q in product(t,repeat=2):
        y=["y"+str(i) for i in range(12)]
        z=[y[k-i] if i<=k else "z"+str(i) for i in range(12)]
        e={frozenset((r[i],r[(i+1)%12])) for r in (y,z) for i in range(12)}
        for h,r,v in [('Y',y,p),('Z',z,q)]:
            e.update(frozenset((h+a,h+b)) for a,b in core)
            e.update(frozenset((h+v[j],r[2+2*j])) for j in range(5))
        e.update(map(frozenset,[(y[11],'e'),('e','f'),('f',z[11])]))
        swap={}
        for h,v in [('Y',p),('Z',q)]:
            if v!=min(t):
                swap.update({h+'A':h+'B',h+'B':h+'A',h+'u':h+'w',h+'w':h+'u'})
        cyc=[swap.get(x,x) for x in paths[k].split()]
        assert len(set(cyc))==len(cyc)==16
        assert all(frozenset((a,b)) in e for a,b in zip(cyc,cyc[1:]+cyc[:1]))
    print(k,len(t)**2)
