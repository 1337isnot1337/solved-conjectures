from collect import *
def cov(E):
    @cache
    def cover(E):
        if not E:return 0
        return 1+min(cover(frozenset(e for e in E if x not in e))for x in min(E))
    t=cover(E)
    un={x for x in de(E) if cover(frozenset(e for e in E if x not in e))==t}
    return t,un
for row in gzip.open('tight.gz','rt'):
 if not row.startswith('CLASS'):continue
 n,m,t=map(int,re.findall(r'\d+',row)[:3])
 if 6*n+7*m-28*t+3:continue
 H=frozenset(frozenset(map(int,e.split('.'))) for e in row.split()[-m:])
 D=de(H)
 for z in [x for x in D if D[x]==1]:
    e=next(e for e in H if z in e)
    L=H-{f for f in H if f&e}
    U=de(H-L).keys()-e
    p,un=cov(L)
    print(row[:30],e,U,un,'w leaves',[x for x in un if de(L)[x]==1],D)
