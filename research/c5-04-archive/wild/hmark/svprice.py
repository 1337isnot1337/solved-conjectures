import numpy as np
from fractions import Fraction
import sys
from pathlib import Path
def load(s,mask):
 with open(('sv%d%s.txt'%(s,'.%d'%mask if mask else '')))as f:
  d=int(next(f))
  a=[int(x)for x in f]
 n=2*4**s
 return d,np.array(a,dtype=object).reshape(-1,n,n)
scale=10**14
def write(folder,beta):
 p,r=beta.numerator,beta.denominator
 Path(folder).mkdir(exist_ok=True)
 for s in range(3):
  d,U=load(s,0);e,E=load(s,1);f,X=load(s,3)
  assert d==e==f
  z=scale*(r*r*U-p*r*(E+E.transpose(0,2,1))+p*p*X)
  a=z//(d*r*r) if s==1 else -((-z)//(d*r*r))
  assert np.max(abs(a))<1.5e10
  np.array(a,np.int64).tofile(folder+'/sv%d.int'%s)
if __name__=='__main__':write(sys.argv[1],Fraction(sys.argv[2]))

