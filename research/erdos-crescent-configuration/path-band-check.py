"""Rank and base-count relaxation; see rank-row-audit.md for withdrawn certificates."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import comb

BANDS = [[(i,i) for i in range(4)],[(0,1)],[(1,3)],[(2,3)],
         [(0,2),(0,3),(1,2)]]

MEDIUM = [(0,1),(2,3)]
MERGED = [BANDS[0],MEDIUM,BANDS[2],BANDS[4]]

def inequalities(B,M,delta,edge_loss,rank_loss,max_rank_loss,
                 bands=BANDS,capped=(),degree_one_targets=()):
    low, high=1-delta,1+delta
    rows=[]
    def le(d,r): rows.append((d,r))
    def eq(d,r):
        le(d,r)
        le({k:-v for k,v in d.items()},-r)
    gaps={edge:{} for band in bands for edge in band}
    costs=defaultdict(dict)
    all_cats={}
    v=0
    for k in range(4*B):
        cats={}
        for E in bands:
            p=v; v+=1; cats[p]=all_cats[p]=1
            flow={(i,j):{} for i,j in E}
            flow.update({(j,i):{} for i,j in E})
            for i in range(4):
                nbr=[j for a,j in flow if a==i]
                if not nbr: continue
                tot={p:-high}
                for degs in product(range(4),repeat=len(nbr)):
                    if not 0<sum(degs)<=(1 if E==MEDIUM and i in capped else 3): continue
                    if any(j!=i and j in degree_one_targets and d>=2 for j,d in zip(nbr,degs)): continue
                    x=v; v+=1; tot[x]=1
                    for j,d in zip(nbr,degs):
                        if d: flow[i,j][x]=d
                        if d>=2: costs[j,j][x]=comb(d,2)
                    for l,h in combinations(range(len(nbr)),2):
                        if degs[l]*degs[h]:
                            costs[tuple(sorted((nbr[l],nbr[h])))][x]=degs[l]*degs[h]
                le(tot,0)
            rank={}
            for i,j in E:
                a,b=flow[i,j],flow[j,i]
                if i!=j: eq({**a, **{x:-d for x,d in b.items()}},0)
                for x,d in a.items():
                    gaps[i,j][x]=F(d,2) if i==j else d
                    # One source pattern can contribute on several pairs.
                    rank[x]=rank.get(x,0)+gaps[i,j][x]
            le({**rank,p:-F(k+1,B)-F(1,M)},0)
            le({**{x:-d for x,d in rank.items()},p:max(0,F(k,B)-max_rank_loss)},0)
        le(cats,F(1,B))
    le({x:-1 for x in all_cats},-4+F(1,M)+rank_loss)
    for (i,j),r in gaps.items():
        if i!=j:
            le(r,high**2)
            le({x:-d for x,d in r.items()},-low**2+edge_loss)
        else:
            le(r,high**2/2)
            le({x:-d for x,d in r.items()},-low**2/2+high/(2*M)+edge_loss)
    for (i,j),r in costs.items(): le(r,(1 if i==j else 2)*high**2)
    return rows,v

def propose(rows,v):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    ijw=[(i,j,float(w)) for i,(a,b) in enumerate(rows) for j,w in a.items()]
    ijw.extend((i,v,-1.) for i in range(len(rows)))
    rr,cc,ww=zip(*ijw)
    A=coo_matrix((ww,(rr,cc)),shape=(len(rows),v+1)).tocsr()
    y=linprog([0]*v+[1], A_ub=A, b_ub=[float(b) for a,b in rows], method='highs')
    if not y.success or y.fun<=0: return []
    return [(i,w) for i,x in enumerate(y.ineqlin.marginals)
            if (w:=round(-1_000_000_000*x))>0]

def exact_margin(rows,v,B,cert,delta):
    c=[F(0)]*v
    total=F(0)
    for i,w in cert:
        assert 0<=i<len(rows) and isinstance(w,int) and w>0
        row,b=rows[i]; total+=w*b
        for x,e in row.items(): c[x]+=w*e
    return sum((min(0,e) for e in c),F(0))*(1+delta)/B-total

def check_rank_coefficients():
    """The first-bin pattern with degrees (1, 2) contributes three edges."""
    rows,_=inequalities(1,1000,F(0),F(0),F(0),F(0),bands=[[(0,1),(0,2)]])
    rank_p=0
    pattern=6
    upper=-(F(1)+F(1,1000))
    rank_rows=[row for row,b in rows if b==0 and row.get(rank_p)==upper]
    assert len(rank_rows)==1 and rank_rows[0][pattern]==3


if __name__=='__main__':
    check_rank_coefficients()
    import json
    import sys
    from pathlib import Path

    if sys.argv[1:] in (['--medium'],['--generate-medium']):
        import base64
        import zlib
        cases=[(32,F(1,200),cap) for cap in [(0,),(1,)]]
        cases += [(16,F(1,50),cap) for cap in [(0,2),(0,3),(1,3)]]
        file=Path(__file__).with_name('path-medium-weights.txt')
        generate=sys.argv[1]=='--generate-medium'
        data=[] if generate else json.loads(zlib.decompress(base64.b64decode(file.read_text())))
        if not generate:
            assert len(data)==len(cases)
        for k,(B,delta,capped) in enumerate(cases):
            rows,v=inequalities(B,1000,delta,F(1,1000),F(1,10000),F(1,10000),
                                bands=MERGED,capped=capped)
            cert=propose(rows,v) if generate else data[k]
            margin=exact_margin(rows,v,B,cert,delta)
            if margin<=0:
                sys.exit(f"Historical medium certificate {capped} fails the corrected rank row ({margin}); see rank-row-audit.md.")
            print(f'medium caps {capped}, deviation {delta}, {len(cert)} weights, exact margin {margin}')
            if generate:
                data.append(cert)
        if generate:
            file.write_bytes(base64.b64encode(zlib.compress(
                json.dumps(data,separators=(',',':')).encode(),9))+b'\n')
        sys.exit(0)

    B,M,delta=16,1000,F(1,25)
    eps,rho,theta=F(1,1000),F(1,10000),F(1,10000)
    rows,v=inequalities(B,M,delta,eps,rho,theta)
    p=Path(__file__).with_name('path-band-weights.json')
    if sys.argv[1:]==['--generate']:
        cert=propose(rows,v)
        assert exact_margin(rows,v,B,cert,delta)>0
        p.write_text(json.dumps(cert,separators=(',',':'))+'\n')
    else:
        assert not sys.argv[1:]
        cert=json.loads(p.read_text())
    margin=exact_margin(rows,v,B,cert,delta)
    if margin<=0:
        sys.exit(f"Historical path certificate fails the corrected rank row ({margin}); see rank-row-audit.md.")
    print(f'{len(cert)} rows, {len(rows)} inequalities, {v} variables, exact margin {margin}')
