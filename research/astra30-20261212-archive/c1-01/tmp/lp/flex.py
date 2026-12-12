from h1d import *
from h1scan import sample
from scan_H import cond
from contextlib import redirect_stdout
from io import StringIO
def layers(cases,flags='xcDF',strict=1,omit=(),cap=0):
 good=[]
 for l,m,f,a,c in cases:
  pr=patch(case(l,m,f,flags=flags,cap=cap,omit=omit),l,m,f,strict)
  with redirect_stdout(StringIO()):res=run(pr)
  if res.status!=2:good.append([l,m,f,a,c])
 print('trials',len(cases),'survive',len(good),np.round(good[:3],5),'flags',flags,strict,omit,flush=True)
 return good
if __name__=='__main__':
 ls=[v for v in sample(650) if cond(*v[:3])]
 layers(ls)
