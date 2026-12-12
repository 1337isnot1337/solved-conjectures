from trial import *
from socket_pair_moment import price_function
m=int(sys.argv[2]);d=int(sys.argv[3]);x=int(sys.argv[4]);w=root/f'w{m}_{m}'
cs,by=pickle.load((w/f'c_{m}_{d}_{x}').open('rb'))
def test(alpha,beta):
 def cap(h,q):
  base=min(cs[h,q],cs[0,q-h])
  r=m/comb(n,3)
  t=(n*comb(p,3)*10-x)/(10*comb(n,6)*(1-r)**2)
  j=(q-h)//3
  guess=Fraction((1-alpha*r)**j*(1-beta*t)**comb(j,2)).limit_denominator(10**12)
  return min(base,guess)
 avg=conditional_outside_prices(m,cap,by)
 pr=different_prices(cap,root/'transfer',root/'supports',supp(),expected_outside=avg)
 joint=joint_cost(m,m,d,d,cap,pr,overlap_credit(cap),avg)
 elem=elementary(cap)
 rootval=float(m*rooted_prices(cap,avg)[0])
 log('rates',alpha,beta,'elem',float(elem),'root',rootval,'diff',float(pr[0,0]),'joint',float(joint),'up',float(joint+elem))
for a,b in [(0,0),(.5,0),(.75,.3),(1,0),(1,1)]:
 test(a,b)

