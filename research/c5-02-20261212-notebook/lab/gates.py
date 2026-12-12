from ring import *
# positions 0..21. B at even, W at odd, original wire u starts after site u and ends before site u+12.
# list inserted vertices for splits: B_i^0, W_i^k (smaller k later), B_i^1, etc.
def med(S):
 # S dictionary cluster to list of splits, decreasing, from 10 down to 2. Empty allowed.
 # orig j between j and j+1.
 M=[];L=[];B=defaultdict(list);cut=defaultdict(list)
 for i in range(11):
  B[i].append(len(L));L.append(2*i)
  for k in sorted(S.get(i,[]),reverse=True):
   q=(2*i+k-1)%11
   cut[q].append((k,len(L)-1))
   L.append(('w',i,k))
   B[i].append(len(L));L.append(2*i)
  L.extend([2*i+1])
  M.append(len(L)-2);M.append(len(L)-1)
 wires=[]
 for j in range(11):
  t=[M[j],M[j+11]];cc=cut.get(j,[])
  if cc:
   if (2*L[cc[0][1]]//2+cc[0][0]-1)%22==j:t=t[::-1]
   # q end going forward at offset k-1. start on boundary behind. k goes down as port advances
   for k,m in sorted(cc,reverse=True):
    assert (L[m]+k-1)%22==M.index(t[-1])
    t[1:1]=[]; wires.append((t[0],m));t[0]=m+1
  wires.append(tuple(t))
 return wires,L,B
def vals(m,N):
 r=[0]*N;a=0
 for k,(x,y) in enumerate(m):
  r[x]^=1<<k;r[y]^=1<<k
 b=[]
 for x in r:b.append(a);a^=x
 return b
def match(N,P):
 m=[i^1 for i in range(N)]
 for v in P:
  l=sorted(v)
  for a,b in zip(l,l[1:]+l[:1]):
   m[a+1]=b;m[b]=a+1
 return [((x-1)%N,(y-1)%N) for x,y in enumerate(m) if x<y]
def feasible(S,P,H,detail=False):
 m,L,B=med(S);N=len(L)
 V=vals(m,N);Q=[]
 for g in P: Q.append([B[x][sum(k>H.get(x,5) for k in S.get(x,[]))] for x in g])
 R=vals(match(N,Q),N)
 for a in range(N):
  for b in range(a):
   d=(V[a]^V[b]).bit_count();r=(R[a]^R[b]).bit_count()
   if d<r:
    if detail:print('fail',L[b],L[a],b,a,d,r)
    return False
 return True
def g(P):
 return [tuple(map(lambda a: ord(a)-97,p)) for p in P.split(',')]
reps=['ai,bd,eh','ai,bd,fh','ai,be,cd,fh','aj,be,cd,fh','aj,be,cd,fi,gh']
if __name__=='__main__':
 for z in reps:
  p=g(z);I=sorted(sum(p,()));print(z)
  for i in I:
   q=[k for k in range(2,11) if not feasible({i:[k]},p,{i:1})]
   r=[k for k in range(2,11) if not feasible({i:[k]},p,{i:10})]
   print(chr(97+i),q,r)
