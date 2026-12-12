exec(open('simple.py').read().split('for m in range')[0])
def test(kind,n):
 y=Q(x);B1=lambda i:Q(B(i)(1+x))*(z(i) if kind else 1)/4**i
 a,b,c=B1(n),B1(n+1),B1(n+2)
 l=[]
 for s in range(101):
  t=F(s,100);u=t*(4+(y-3)*t)
  d=c-2*b*u+a*u*u
  if min(d)<0:l.append((s,[i for i,h in enumerate(d) if h<0][:3]))
 return (l[:1],l[-1:]) if l else True
for n in [0,1,2,3,4,6,9,20,50,100,200]:
 print(n,test(1,n),test(0,n),flush=True)
