exec(open('rneed.py').read().split('for i in range(q):')[0])
D=np.load('dmat'+sys.argv[1]+'.npy')
c2=2**.5-1
p0=1-1/(8*c2)
def norm(i,j):
 a=i.bit_count();b=j.bit_count();d=(i&j).bit_count()
 if not d: return 0.
 g=gain(a,b,d)
 def ratio(p):
  f=p+c2*max(0,1-8*c2*(1-p))
  w=2*p-1
  return (p-g*f-3/7)/(sqrt(2*l[a-1,b-1]*l[b-1,a-1])*min(1.14*w,.1+.9*w))
 return max(0,ratio(1.),ratio(p0))
def spec(i,k):
 J=[j for j in range(1,2**q) if i!=j and j&(1<<k) and norm(i,j)>.001]
 B=np.zeros((len(J),len(J)))
 for n,j in enumerate(J):
  for m,r in enumerate(J):
   if j==r:continue
   a=j.bit_count();b=r.bit_count();d=(j&r).bit_count()
   B[n,m]=D[a,b,d]*(norm(i,j)*norm(i,r))**.5
 if not J:return
 w,y=np.linalg.eigh(B)
 print(i.bit_count(),k,len(J),round(w[-1],4),[(j.bit_count(),(i&j).bit_count(),round(norm(i,j),3),round(abs(y[n,-1]),2)) for n,j in enumerate(J) if abs(y[n,-1])>.25][:6])
for a in range(1,q+1):
 i=2**a-1;spec(i,0)
 if a<q:spec(i,a)
