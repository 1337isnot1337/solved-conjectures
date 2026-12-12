from h1red import *
from h1scan import sample
from contextlib import redirect_stdout
from io import StringIO
def cond(la,m,f):
 e=2*(.5-u)/la;r=.5+e/2;b=u-la*(r-u); T=f*(2*m-1)/e;k=la*la/T
 L=3*b-2*m;d=2*m-1
 return L>min(1/6+1.5*d,2*np.sqrt(d/3))
def check(ls,flags='xcDF',omit=(),cap=1):
 success=[]
 for i,(l,m,f,a,c) in enumerate(ls):
  pr=case(l,m,f,flags=flags,cap=cap,omit=omit)
  with redirect_stdout(StringIO()):res=run(pr)
  if res.status==0:success.append((l,m,f,a,c))
 print(flags,len(ls),len(success),np.round(success[:2],5),flush=True)
 return success
if __name__=='__main__':
 ls=[v for v in sample(220) if cond(*v[:3])]
 print(len(ls),flush=True)
 for omit in [(),('azprice','h1tcap','h1xcap'),('edge','pair')]:
  check(ls[:25],omit=omit)
