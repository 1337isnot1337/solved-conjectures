"""Check the exact seven-edge exchange and the lifted tight boundary paths."""
from itertools import pairwise,product


def pairs(path):
    return {frozenset((a,b)) for a,b in pairwise(path)}


def vertex(i):
    return ("old",i)


def L(i):
    return ("left",i)


def R(i):
    return ("right",i)


def adj(edges,v):
    return {next(iter(e-{v})) for e in edges if v in e}


def old(i,j):
    return [vertex(p) for p in range(i,j+1)]


def ears(arm,blocks,E):
    out=set()
    for i in range(len(arm)-3):
        a,b=arm[i],arm[i+3]
        for x,y in blocks:
            if (x in adj(E,a) and y in adj(E,b)) or (y in adj(E,a) and x in adj(E,b)):
                out.add((i-4,frozenset((x,y))))
    return {k for k,_ in out}


def audit_graph(arm,blocks,E):
    assert pairs(arm)<=E and len(arm)==len(set(arm))
    owners=set(arm)
    ext={v for p in blocks for v in p}
    assert len(ext)==2*len(blocks) and not ext&owners
    assert owners|ext=={v for e in E for v in e}
    assert all(frozenset(p) in E for p in blocks)
    assert all(len(adj(E,v))<=3 for v in owners|ext)


def alternating(p,blocks,E):
    assert len(set(p))==len(p) and pairs(p)<=E
    assert all(frozenset((a,b)) in {frozenset(z) for z in blocks}
               for a,b in zip(p[1:-1:2],p[2:-1:2]))


def fixture(a,b,c,x,y):
    arm=old(-4,12)
    E=pairs(arm)
    blocks=[]
    names={"A":0,"B":4,"F":-2,"M":2,"T":6}
    for k in ["A","B"]+([ "F"] if a else [])+(["M"] if b else [])+(["T"] if c else []):
        s=names[k]
        E|=pairs([vertex(s),L(k),R(k),vertex(s+3)])
        blocks.append((L(k),R(k)))
    E|=pairs([L("B"),R("X"),L("X"),R("A")])
    blocks.append((L("X"),R("X")))
    if x:
        E|=pairs([vertex(-2),L("Y"),R("Y"),L("A")])
        blocks.append((L("Y"),R("Y")))
    if y:
        E|=pairs([R("B"),L("Z"),R("Z"),vertex(9)])
        blocks.append((L("Z"),R("Z")))
    P=[vertex(0),L("A"),R("A"),L("X"),R("X"),L("B"),R("B"),vertex(7)]
    alternating(P,blocks,E)
    audit_graph(arm,blocks,E)
    assert ears(arm,blocks,E)=={names[k] for k in names if k in ("A","B") or {"F":a,"M":b,"T":c}[k]}
    newarm=old(-4,-1)+P+old(8,12)
    newblocks=[z for z in blocks if z[0][1] not in ("A","X","B")]
    newblocks.extend((vertex(k),vertex(k+1)) for k in (1,3,5))
    audit_graph(newarm,newblocks,E)
    assert ears(newarm,newblocks,E)=={2}|({-2} if x else set())|({6} if y else set())
    if 1+x+y>=2+a+b+c:
        assert not a and not c and x+y>=1+b
        qpaths=[]
        if x:
            qpaths.append([vertex(-2),L("Y"),R("Y"),*P[1:]])
        if y:
            qpaths.append([*P[:-1],L("Z"),R("Z"),vertex(9)])
        if b:
            qpaths.append([vertex(-2),L("Y"),R("Y"),*P[1:-1],L("Z"),R("Z"),vertex(9)])
        for q in qpaths:
            assert abs(q[-1][1]-q[0][1])==len(q)-1 in (9,11)
            assert not set(q[1:-1])&set(arm)
            alternating(q,blocks,E)
        return len(qpaths)
    return 0


if __name__=="__main__":
    fixtures=extensions=0
    for a,b,c,x,y in product((0,1),repeat=5):
        if a+x>1 or c+y>1:continue
        extensions+=fixture(a,b,c,x,y)
        fixtures+=1
    print(f"Checked {fixtures} local exchanges and {extensions} actual tight length-nine or length-eleven paths.")
