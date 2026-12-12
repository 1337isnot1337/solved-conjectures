from redpr import *
from red2 import setup
for h,s1,t,al in [(H,S,T,.3),(H,S,.9*T,.3),(H,S,T,1/3),(H,S,.9*T,1/3),(2,.095,4.4128,.30),(2,.095,4.4128,1/3)]:
 for strength in [0,1,2,3]:
  prob=setup(grid(h),H=h,s=s1,T=t,alpha=al,strong=strength)
  print(round(h,2),round(t,2),round(al,3),strength,int(primal(prob,False)is not None),flush=True)
