from start import *
from socket_pair_moment import price_function
from cut_transfer import partitions
from socket_price_transfer import SHORE_SCALE,TYPE_SCALE,FRAMES
from collections import Counter
from math import ceil,comb
def price6(cap,avg,masks,verbose=False):
 fn=price_function(26,cap,SHORE_SCALE,signature_only=True,expected_outside=avg)
 den=FRAMES*SHORE_SCALE**2
 def rewrite(mask):
  small=0
  for key,v in fn(*mask):
   a,b,i,r,s=key
   if min(a,b)<6:continue
   if a==6:
    small+=v*(1+(b>6))
   elif b!=6:
    yield key,v
  if small:yield (6,6,0,0,0),small
 def rev(k):a,b,i,r,s=k;return b,a,i,s,r
 rows=[[(key,(v*1275*TYPE_SCALE+den-1)//den)for key,v in rewrite(m)]for m in masks]
 keys=sorted({k for row in rows for k,_ in row}|{rev(k)for row in rows for k,_ in row})
 ii={k:i for i,k in enumerate(keys)}
 text=[f"{len(masks)} {len(keys)}"," ".join(str(ii[rev(k)]) for k in keys)]
 for row in rows:text.append(" ".join(map(str,[len(row),*(j for k,x in row for j in (ii[k],x))])))
 s=subprocess.check_output([W/'transfer',W/'supports'],input='\n'.join(text)+'\n',text=True)
 prices={(int(r),int(k)):Fraction(int(v),TYPE_SCALE)for r,k,v in (t.split()for t in s.splitlines())}
 a=[sum(v for k,v in rewrite((3,0,0,0,i)))for i in (0,1)]
 assert min(a)>0
 credit=Fraction(32*min(a),20*den)
 return prices,credit
def score(m0,m1,d0,d1,x0,x1,work,verbose=1,save=0):
 box=(m0,m1,d0,d1,x0,x1)
 fn=work/('caps'+'_'.join(map(str,box)))
 if not fn.exists():
  def get(op,h):return call([W/'caps',op,h,*box,0],work/str(h))
  data={}
  for h in (0,1,2,5):
   for row in get('caps',h).splitlines():
    q,v=map(int,row.split());data[h,q]=Fraction(v,UNIT)
  by={}
  for row in get('caps-by-count',5).splitlines():
   q,v,c=map(int,row.split());by.setdefault(q,[]).append((v,Fraction(c,UNIT)))
  if save:pickle.dump((data,by),open(fn,'wb'))
 else:data,by=pickle.load(open(fn,'rb'))
 def cap(h,q):return min(data[h,q],data[0,q-h])
 avg=conditional_outside_prices(m0,cap,by)
 pr,cr=price6(cap,avg,supp())
 old=joint_cost(m0,m1,d0,d1,cap,pr,overlap_credit(cap),avg)+elementary(cap)
 x=max(x0,10*d0+max(ceil(Fraction(114*m0-28050,10)),ceil(Fraction(114*m0-28050-9*d0,2))))
 v=old-cr*x
 if verbose:log('charge',box,*(round(float(z),5)for z in [old,cr*x,v]))
 return ceil(v*UNIT)
def limits(m0,m1,d0,d1):
 h=114*m0-28050
 return 10*d0+max((h+9)//10,(h-9*d0+1)//2),10*d1+114*m1-28050
def sample(m0,m1,work):
 for m in sorted({m0,m1,(m0+m1)//2}):
  for d in (0,4250,8925):
   for x in limits(m,m,d,d):
    box=(m,m,d,d,x,x)
    k=score(*box,work,save=1)
    p=call([W/'mass','joint',9,*box,1],work/'9').split()
    log('margin',box,round((int(p[0])-k)/UNIT,6))
if __name__=='__main__':
 m0,m1=map(int,sys.argv[1:3]);work=prep(m0,m1)
 l,h=map(int,sys.argv[3:5])
 sample(l,h,work)

