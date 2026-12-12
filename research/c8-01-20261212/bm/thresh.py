from core import *
import numpy as np
from math import log2
def translate(e,t):
 a,b=t.as_integer_ratio()
 n=e.degree()
 # evaluate d(u)=b^N e(u/b)
 z=P([(int(v)<<(b.bit_length()-1)*(n-i)) for i,v in enumerate(e)])
 return z(x+a)
def threshold(z):
 N=z.degree()
 lo,hi=0,128
 idx=None
 while hi>lo+1:
  mid=(hi+lo)//2;t=mid/128-1
  d=translate(z,t)
  neg=[i for i,k in enumerate(d) if k<0]
  if neg: lo=mid;idx=neg
  else:hi=mid
 return hi/128,idx[:2] if idx else [],idx[-2:] if idx else []
