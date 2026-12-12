exec(open('stats.py').read().split('for s in open')[0])
S6=sets(15,6);T3=sets(15,3)
RR=[(a,b)for a in T3 for b in T3 if a<b and not a&b]
def edges(f):
 D=range(16)
 P=[[list(f[i]).index(c)for i in D] for c in range(1,16)]
 b=[0]*65536
 for p in P:
  mm=[(1<<i)+(1<<p[i])for i in D if i<p[i]]
  for k in (2,3):
   for v in it.combinations(mm,k):b[sum(v)]+=1
 G={x for x in T3 if not b[1+2*x]};Y={x for x in T3 if b[1+2*x]};c=[0]*32768;p=[0]*32768;h=[0]*32768;r=[0]*32768
 for x,y in RR:
  c[x+y]+=x in G and y in G
  p[x+y]+=x in Y and y in Y
  h[x+y]+=b[1+2*x]+b[1+2*y]
 for s in S6:
  r[s]=sum(c[32767^s^x] for x in G if not s&x)//3
 R=sum(c[s]*r[s]for s in S6)//10
 A=np.array([[c[s],p[s],h[s],r[s],r[s]*c[s],b[2*s]]for s in S6 if b[2*s]])
 print(len(G),R,A.sum(axis=0),A[:,4].sum()/R)
 print(np.round(A.mean(axis=0),2))
 for x in range(13):
  a=A[A[:,2]==x]
  if len(a):print(x,len(a),np.round(a.mean(axis=0),2))
if __name__=='__main__':
 for s in open('examples'):
  tag,f=fac(s); print(tag);edges(f)
