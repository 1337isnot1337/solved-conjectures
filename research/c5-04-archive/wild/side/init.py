from q import *
import pickle
def matchs(X,k):
 if k==0:yield ();return
 if len(X)<2*k:return
 u,*Y=X
 for v in Y:
  for rest in matchs([i for i in Y if i!=v],k-1):
   yield ((u,v),)+rest
 for rest in matchs(Y,k):
  yield rest
def gen():
 for b,i in types:
  for mm in matchs(list(range(10)),2+i):
   if (mm[0][0]==0)==b:yield mm
def kind(m):return len(m)-2+3*(m[0][0]==0)
def tag(M,N):
 a={u:v for e in M for u,v in (e,e[::-1])}
 b={u:v for e in N for u,v in (e,e[::-1])}
 rem=set(range(10));Z=[]
 while rem:
  st=[next(iter(rem))];v=[]
  while st:
   p=st.pop()
   if p in rem:
    rem.remove(p);v.append(p)
    st.extend(m[p]for m in (a,b)if p in m)
  d=min([i for i in v if (i not in a or i not in b)]+[10]);ord=[]
  y=0 if d==10 and 0 in v else v[0] if d==10 else d
  while y not in ord:
   ord.append(y)
   t=next((m[y]for m in (a,b)if y in m and m[y] not in ord),None)
   if t is None:break
   y=t
  def desc(r):
   base=(len(v),d==10)
   if d==10:return base+(int(0 in v),)
   return base+(int(r[0] in a),0 if 0 not in v else r.index(0)+1)
  Z.append(min(desc(ord),desc(ord[::-1])))
 return tuple(sorted(Z))
def basic():
 full=list(gen())
 print(len(full),flush=True)
 pairs={};rev=[]
 for k,(b,i) in enumerate(types):
  m=tuple(canonical(b,i));r=set(m)
  for n in full:
   if r.intersection(n):continue
   d=(k,kind(n),tag(m,n))
   if d in pairs:continue
   pairs[d]=(m,n)
   rev.append((kind(n),k,tag(n,m)))
  print(k,len(pairs),flush=True)
 keys=list(pairs);lookup={v:i for i,v in enumerate(keys)}
 indices=[lookup[x]for x in rev]
 for (m,n),l in zip(pairs.values(),indices):
  b,d=list(pairs.values())[l]
  assert Counter(zip(costs(m),costs(n)))==Counter(zip(costs(d),costs(b)))
 with open('pairs','wb')as f:pickle.dump((list(pairs.values()),indices),f)
if __name__=='__main__':basic()
