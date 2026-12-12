from sqprice import *
import itertools
@cache
def fast(n,m,e):
 p1,loads,l,p=metrics(n,e)
 y=allrows(n,e)
 k=n//2;w=comb(n,2)
 res={}
 for j,mass,pair in loads:
  C=0
  W={((a,i),(b,r),h):float(U.get((j,2),0))for (_,a,b,i,h,r),U in y.items()}
  for A in sorted(set(a for a,b,h in W)):
   root,s=A;u=3-root-2*s;rem=k-u-s
   weights={(b,r):x for (a,b,r),x in W.items() if a==A}
   other=sorted({b for b,r in weights})
   init=weights[(0,0),0]
   limits={(0,1):2*rem,(1,0):2*k,(1,1):rem}
   cost=(m-1)*init+sum(max(0,weights[b,0]-init)*num for b,num in limits.items()if (b,0)in weights)
   for r in range(1,u+1):
    diffs={b:max(0,weights[b,r]-max(init,*[weights[b,i]for i in range(r)])) for b in other if (b,r)in weights}
    reg=max([v for b,v in diffs.items()if not b[0]]+[0])
    mark=max([v for b,v in diffs.items()if b[0]]+[0])
    cost+=reg*comb(u,r)*[m-1,3*k,3,1][r]+max(0,mark-reg)*comb(u,r)*[3*k,3,1,0][r]
   C+=cost*counts(n,m,A)
  res[j]=float(p)*C
 return res
def universal(n,m,a,b):
 w=comb(n,2)
 root=prep(n,a,b);tab={}
 for i in range(1,n//3+1):
  q=3*i;v0,v1=cm.distinct_interval(n,1,n,w,m,q)
  rows=[tuple(map(int,s.split()[1:]))for s in (root/f'root-{q}.txt').read_text().splitlines()]
  tab[q]=[(h if v0<=j<=v1 else (1,0))for j,h in enumerate(rows)]
 tab[0]=[tuple(map(int,s.split()[1:]))for s in (root/f'root-{n}.txt').read_text().splitlines()]
 return tab
def check(n,m,a,b):
 t=universal(n,m,a,b)
 C=SQ(n,m,3)
 C.env=lambda k:max((v for _,v in t[3*k]),default=0)/1e8 if k>0 else 1.
 p,d=lower(n,m,3,0,t)
 ch,k,ds=C.estimate()
 old=lower.__globals__['MM'];lower.__globals__['MM']=fast
 p,f=lower(n,m,3,0,t)
 lower.__globals__['MM']=old
 print(m,a,b,round(p,5),round(d,6),round(f,6),round(ch,6),round(2*p-d-ch,6),round(2*p-f-ch,6),flush=True)
if __name__=='__main__':
 for m in (700,630,780,903):
  check(43,m,m,m)
  for a,b in [(301,903),(max(301,m-25),min(903,m+25)),(max(301,m-5),min(903,m+5))]:check(43,m,a,b)

