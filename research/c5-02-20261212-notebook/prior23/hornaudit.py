import collections
from checkrows import *
deck=json.load(open("decks.json"))
c=json.load(open("cert.json"))
coeff={}
def readA():
 global a
 a=read('u8_decomp_all')
 for i,(row,n) in enumerate(zip(c['descriptors'],c['descriptor_numerators'])):
  if row['kind']!='horn':continue
  R=row['root'];t=list(map(tuple,row["cycle"]))
  v={}
  for h in range(5):
   for j in range(5):
    v[t[h],t[j]]= -3 if (j-h)%5==1 else 1
  coeff[i]=(R,v)
def trial(w):
 m=C()
 for j,*n in deck:
  if not (wt:=mass(n,w)):continue
  m[j]+=wt
 ds=collections.defaultdict(dict)
 for j in m:
  H=collections.defaultdict(C)
  for i,x,y in a['decomp'][j]:H[i][tuple(x),tuple(y)]+=1
  for i,d in H.items():ds[i][j]=d
 neg=[]
 for i,(r,v) in coeff.items():
  if r not in ds:continue
  b={k:sum(v.get(l,0)*z for l,z in u.items()) for k,u in ds[r].items()}
  if (q:=sum(x*m[k] for k,x in b.items()))<0:neg.append((sum(x!=0 for x in b.values()),i,r,q,b))
 print(w,len(m),len(neg),flush=True)
 if not neg:return
 n,i,r,q,b=min(neg)
 print("negative",n,i,r,q,F(q,90*sum(w)**10),c["descriptors"][i],c["descriptor_numerators"][i])
 for k,l in b.items():
  if l:
   v=coeff[i][1]
   print(k,l,m[k],[n for j,*n in deck if j==k and mass(n,w)][:2],{p:u for p,u in ds[r][k].items() if v.get(p)})
 print('support',sorted(m))
if __name__=='__main__':
 readA()
 for w in ([3,3,0,0,0,2],[1,5,0,0,0,0],[1,1,1,1,0,1],[4,4,4,4,4,5]):trial(w)

