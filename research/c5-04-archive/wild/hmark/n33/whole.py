from gap import *

def complete(z):
 m=sum(z);k=len(z).bit_length()-1
 marks=[j for j,w in enumerate(z)for _ in range(w)]
 s=Counter()
 for j in range(k):
  a=sum(1<<x for x,b in enumerate(marks)if b>>j&1)
  if 2*a.bit_count()>m:a^=(1<<m)-1
  s[a]+=1
 fields=[(0,I,1)]
 for a,w in s.items():
  i=a.bit_count()
  fields.append((a,(3*i,"U"),w))
  if i==1:fields.append((a,D,1))
 out=Counter()
 for a,i,u in fields:
  for b,j,v in fields:
   if i>j:continue
   l=(a&b).bit_count()
   out[slot(m,i,j,l)]+=u*v/(comb(m,a.bit_count())*comb(a.bit_count(),l)*comb(m-a.bit_count(),b.bit_count()-l))
 return out

def pass_count(z,r):
 m=sum(z);k=len(z).bit_length()-1
 x=0
 for b in product([-1,0,1],repeat=k):
  s=sum(w for i,w in enumerate(z)if all(not a or ((i>>j&1)==1)==(a==1)for j,a in enumerate(b)))
  x+=(-1)**sum(a!=0 for a in b)*comb(s,r)
 return x/comb(m,r)

def full(model,extra=3):
 m=11
 sets=[z for k in range(1,extra+1)for z in types(k)]
 v={z:variable("exact",z)for z in sets}
 model.ge(*[q for z,q in v.items()if len(z)>4])
 gains=defaultdict(Form)
 for z,w in v.items():
  for p,r in complete(z).items():
   gains[p][next(iter(w))]=r
 class L:
  pass
 obs=object.__new__(Frame)
 obs.model=model;obs.h=33;obs.t=0
 keys=[I,D]+[(3*i,"U")for i in range(1,6)]
 @cache
 def val(i,j,l):
  return obs.raw(i,j,3*l)-gains[slot(11,i,j,l)]
 @cache
 def mat(i,j,level):
  return integrated(m,level,(i[0]//3,i[1]),(j[0]//3,j[1]),lambda a,b,l:val(i,j,l))
 for level in range(6):
  small=[i for i in keys if i[0]>=3*level]
  model.psd(("whole",level),table(small,lambda i,j:mat(i,j,level)),[inverse_norm(m,i[0]//3,level)for i in small])
 counts=[comb(m,i)*field((3*i,"U"))for i in range(1,6)]
 counts[0]=counts[0]-m*field(D)
 counts.append(m*field(D))
 F1=sum(counts);p=field(I)
 def mix(v,w):
  return sum((a*b*mat(i,j,0)for i,a in v.items()for j,b in w.items()),Form())
 non=[*counts,3*counts[-1]-comb(m,1)*field(U)]
 for i,j in combinations_with_replacement(non,2):
  a=min(k[0]for k in i)//3;b=min(k[0]for k in j)//3
  for l in range(min(a,b)+1):
   model.ge(bilinear(val,i,j,l))
 for i in counts:
  for a in range(4):model.ge(mix(i-a*p,i-(a+1)*p))
 for i in non:model.ge(mix(F1-(extra+1)*p,i),mix(p,i))
 y0=mix(F1,p);z0=mix(F1,F1);x0=mix(p,p)
 for i in range(extra+1,11):model.ge(z0-(2*i+1)*y0+i*(i+1)*x0)
 model.ge(x0,y0-(extra+1)*x0)
 X,Y,Z=Form(),Form(),Form()
 for r in range(2,8):
  L=model.levels[3*r]
  def mean(i,j):
   return integrated(r,0,(i[0]//3,i[1]),(j[0]//3,j[1]),lambda a,b,l:L.moment(i,j,l*3))
  G=Form({(3*i,"U"):F(comb(r,i),1+int(2*i==r))for i in range(1,r//2+1)})
  x=L.p;y=sum(c*L.avg(i)for i,c in G.items())
  z=sum(c*d*mean(i,j)for i,c in G.items()for j,d in G.items())
  for k in range(1,extra+1):
   t=variable('u',r,k)
   model.eq(t-sum((pass_count(a,r)*v[a]for a in sets if len(a)==2**k),Form()))
   x=x-t;y=y-k*t;z=z-k*k*t
  dx=x-X;dy=y-Y;dz=z-Z
  X,Y,Z=x,y,z
  for a,b,c in ((dx,dy,dz),(x0-x,y0-y,z0-z)):
   model.ge(a,b-(extra+1)*a)
   model.psd(('tailp',r),[[a,b],[b,c]],[1,1])
   for e in range(extra+1,12):model.ge(c-(2*e+1)*b+e*(e+1)*a)
 print('full',len(sets),len(model.upper),flush=True)

