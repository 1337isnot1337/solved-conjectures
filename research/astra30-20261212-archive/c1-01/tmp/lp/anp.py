from pr1 import *
ar=np.loadtxt('prcands1')[[1,2,4,7],3:]
z=pricecheck(ar)
for i,x in enumerate(ar):
 print('row',i)
 print(' '.join(k+'='+str(round(z[k][i],6))for k in 'R rho Delta price cr M P L g G W0 J extra c aa D ds sn ps pvmin slope Gslack xp low skip'.split()if k in z))
 print(' '.join(k+'='+str(round(v[i],5))for k,v in z['tests'].items()))
