from pathlib import Path
import numpy as np
scale=10**14
for s in range(3):
 with open('sv%d.txt'%s)as f:
  b=int(next(f))
  z=[int(y)*scale for y in f]
  a=[x//b if s==1 else -((-x)//b)for x in z]
  assert max(map(abs,a))<41*10**8
  np.array(a,np.int64).tofile('sv%d.int'%s)

