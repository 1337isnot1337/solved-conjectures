from new import *
def unmodified(m0,m1,d0,d1,x0,x1,work,verbose=1,save=0):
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
 pr=different_prices(cap,W/'transfer',W/'supports',supp(),expected_outside=avg)
 joint=joint_cost(m0,m1,d0,d1,cap,pr,overlap_credit(cap),avg)
 ret=ceil(UNIT*joint)+ceil(UNIT*elementary(cap))
 if verbose:log('classic',box,ret)
 return ret
if __name__=='__main__':
 from runfit import verifyrow,probe
 w=W/'fit-1185-1204'
 for d,e,y in [(0,2200,74000),(0,1100,64000)]:
  box=(1185,1204,d,e,limits(1185,1204,d,e)[0],y)
  k=unmodified(*box,w,save=1)
  p=probe(w,1204,d,limits(1204,1204,d,e)[0])
  log('classic gap',(p-k)/UNIT)
  if p>k:log(verifyrow(w,box,k,60))
