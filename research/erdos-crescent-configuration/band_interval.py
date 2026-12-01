"""Verify separated or nearly pure three-block bounds with rational certificates."""

from fractions import Fraction as F
from collections import defaultdict
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import sys

def model(B,N,lo,hi,edge_loss=F(0),rank_loss=F(0), loss_per_rank=F(0)):
    P=[(0,1),(0,2),(1,2)]
    out=[]
    def row(dic,b):
        out.append((dic,b))
    for k in range(B):
        l=max(0,F(k,B)-loss_per_rank); h=F(k+1,B)+F(1,N); p=7*k
        row({p+r:1 for r in range(4)},F(1,B))
        for z,(i,j) in enumerate(P):
            if l>3*min(hi[i],hi[j]):row({p+z+1:1},0)
        es={p+r+4:1 for r in range(3)}
        row({**es,p:-h},0)
        row({**{i:-v for i,v in es.items()},p:l},0)
        for i in range(3):row({p+4+i:1,p:-F(3,2)*hi[i]},0)
    row({7*k+r:-1 for k in range(B) for r in range(4)},-1+F(1,N)+rank_loss)
    for z,(i,j) in enumerate(P):
        row({7*k+1+z:max(0,F(k,B)-loss_per_rank) for k in range(B)},hi[i]*hi[j])
        row({7*k+1+z:-F(k+1,B)-F(1,N) for k in range(B)},-lo[i]*lo[j]+edge_loss)
    for i in range(3):
        row({7*k+4+i:1 for k in range(B)},hi[i]**2/2)
        row({7*k+4+i:-1 for k in range(B)},-lo[i]**2/2+hi[i]/(2*N)+edge_loss)
    # Pick one affine internal bound in each bin, maximizing it for the
    # nominal average allocation of incident edges proportional to block size.
    for i in range(3):
        co={}
        for k in range(B):
            l=max(0,F(k,B)-loss_per_rank);h=F(k+1,B)+F(1,N); p=7*k
            for z,pair in enumerate(P):
                if i in pair:
                    j=pair[0] if pair[1]==i else pair[1]
                    co[p+1+z]=max(0,l-hi[j],2*l-3*hi[j])
            if l>=F(3,4):co[p]=-3*hi[i];co[p+4+i]=4
            elif l>=F(1,2):co[p]=-hi[i];co[p+4+i]=2
        row(co,hi[i]**2)
    return out

def find(rows,B):
    A=lil_matrix((len(rows),7*B+1)); b=[]
    for r,(co,rhs) in enumerate(rows):
        for i,v in co.items(): A[r,i]=float(v)
        A[r,7*B]=-1
        b.append(float(rhs))
    c=[0]*(7*B)+[1]
    x=linprog(c,A_ub=A.tocsr(),b_ub=b,method='highs')
    if not x.success or x.fun<=1e-8:return None
    cert=[(r,round(-v*10**7)) for r,v in enumerate(x.ineqlin.marginals) if round(-v*10**7)>0]
    return cert

def check(rows,B,cert):
    C=defaultdict(F); R=F(0)
    for r,w in cert:
        assert 0<=r<len(rows) and isinstance(w,int) and w>0
        co,rhs=rows[r]
        R+=w*rhs
        for i,v in co.items():C[i]+=w*v
    # All count variables are bounded by 1/B; the same is true of each
    # internal edge-mass variable since ranks are <1 and bin occupancy <=1/B.
    L=sum((min(0,C[i]) for i in range(7*B)), F(0))/B
    return L-R

def cover(B,N,maxdepth,edge_loss=F(0),rank_loss=F(0),loss_per_rank=F(0)):
    pending=[(F(18,100),F(1,3),F(18,100),F(41,100),0)]
    totals=[0,0,0]; fails=[]
    while pending:
        cl,ch,bl,bh,dep=pending.pop()
        bl=max(bl,cl)
        bh=min(bh,(1-cl)/2)
        ch=min(ch,bh)
        if cl>ch or bl>bh:
            totals[2]+=1; continue
        al=max(bl,1-bh-ch);ah=1-bl-cl
        if al>ah:
            totals[2]+=1; continue
        # Two crude rank budgets can prune boxes wholly outside feasibility.
        low=al*bl+al*cl+bl*cl
        cap=3*bh+loss_per_rank
        if low>(cap**2+cap/N)/2+edge_loss:
            totals[2]+=1; continue
        rr=model(B,N,[al,bl,cl],[ah,bh,ch],edge_loss,rank_loss,loss_per_rank)
        cert=find(rr,B)
        if cert and check(rr,B,cert)>0:
            totals[0]+=1; continue
        if dep>=maxdepth:
            fails.append((cl,ch,bl,bh)); continue
        if ch-cl>=bh-bl:
            m=(cl+ch)/2
            pending.extend([(cl,m,bl,bh,dep+1),(m,ch,bl,bh,dep+1)])
        else:
            m=(bl+bh)/2
            pending.extend([(cl,ch,bl,m,dep+1),(cl,ch,m,bh,dep+1)])
        totals[1]+=1
        if totals[1]%100==0:print(totals,len(fails),file=sys.stderr,flush=True)
    return totals,fails


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--minority', action='store_true')
    args = parser.parse_args()
    opts = {}
    if args.minority:
        epsilon, theta = F(1,10**8), F(1,10**4)
        opts = dict(edge_loss=epsilon*(1+1/theta),
                    rank_loss=epsilon/theta, loss_per_rank=theta)
    stats, failures = cover(B=64, N=10000, maxdepth=18, **opts)
    print('Certified, subdivided, pruned:', stats)
    print('Unresolved boxes:', len(failures))
    if failures:
        print('First unresolved box:', failures[0])
        sys.exit(1)
