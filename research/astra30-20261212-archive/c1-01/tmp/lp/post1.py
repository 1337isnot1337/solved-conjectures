from post import *
for j,x in enumerate(np.loadtxt('post2')):
 print('row',j,'H',params(x[:6])['H'],flush=True)
 for k0 in ([0]if x[-2] else [])+([1,2]if x[-1] else []):
  p=params(x[:6])
  examine(p,ty=1,alo=x[6]-1e-5,ahi=x[7]+1e-5,Bmin=x[9]-1e-5,high=k0,detail=True)
