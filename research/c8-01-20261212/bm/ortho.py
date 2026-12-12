from core import *
import numpy as np
def canonical(m,t=0,var=False):
 H=[[Q(B(i+j+t)(x+1)) for j in range(m)] for i in range(m)]
 for j in range(m):
  # descending excess d above 2i+t, subtract row i y^d via triangular (from higher i first reduces? higher i can alter lower i at d; lower cannot affect higher)
  for d in range(j,0 if var else -1,-1):
   for i in reversed(range(j)):
    deg=d+2*i+t
    if H[i][j][deg]==0:continue
    a=Q(x)**d*H[i][j][deg]/H[i][i][2*i+t]
    for k in range(m):H[k][j]-=a*H[k][i]
    for k in range(m):H[j][k]-=a*H[i][k]
 return H
if __name__=='__main__':
 from flint import fmpq_mat
 for t in range(5):
  H=canonical(8,t)
  print(t)
  for j in range(8):
   for k in range(j):assert H[j][k].degree()<=2*k+t
   if j<=3:print(H[j][:j+1])
   c=[]
   for d in range(2*j+t+1):
    a=range(max(0,(d-t+1)//2),j+1)
    if fmpq_mat([[H[p][q][d] for q in a] for p in a]).det()<=0:c.append(d)
   if c:print('fail',j,c)
