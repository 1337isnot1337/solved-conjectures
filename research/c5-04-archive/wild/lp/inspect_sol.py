from l import *
from split import *
def show(file):
 x=np.load(file)
 m=round(x[1]*220);b=round(x[2]*462);eq,ie,cls,deg=constraints(m,b)
 nv=N+len(cls)+len(deg)
 print(file,m,b,len(x))
 print('big',[(i,round(x[i],5),P[i])for i in range(8)])
 for h in (0,1):
  c=sum(x[N+j]*((w>>4).bit_count() if h else (3-(w>>4).bit_count()))for j,(d,w)in enumerate(cls) if (w&15)==0)
  print(h,c*15400)
 if len(x)<nv+1:return
 addrows,values=splitrows(cls,nv)
 for u in (0,1):
  keys=['mass','forb','f2','valid','p','cd','pcorr','a-b','u2']
  v=np.zeros(len(keys))
  for ((a,b),(c,d),t),p in zip(values,x[nv:]):
   if t!=u:continue
   h=a+c+2*(b+d);i=10-a-b;j=10-c-d
   v+=np.array([1,h,h*h,i+j,b+d,i*j,b*d,(a+2*b-c-2*d)**2,(i+j)**2])*p
  print(u,*[f'{s}={w/v[0]:.4f}'for s,w in zip(keys,v)])
for f in sys.argv[1:]:show(f)
