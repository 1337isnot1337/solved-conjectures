from tall import *
import inspect
src=inspect.getsource(pair_bound).replace("z * 2**(2*k-len(q))","z")+""
src=src.replace('z)\n    return bound','z)*prod(a**i+(1-a)**i for i in q)\n    return bound')
src+=inspect.getsource(tail).replace("F(j, 2**(j-1))","sum(a**r*(1-a)**(j-1-r) for r in range(j))").replace('F(9, 32)','F(282,1000)').replace('v = F(K+2, 2**(K-1))','v = a**K*((K+1)-K*a)/(1-a)**2').replace('require(cost < F(14, 25), cost)','print(float(cost))')
exec(src)
for t in [501,502,505,510,515,520]:
 a=F(t,1000)
 print(t,'loss',sum((F(3, 5)+h)*2*comb(K, d)*(K-d+1)*float(a)**(K-d) for d,h in enumerate((180,10,1))),float(pair_bound(3)),float(pair_bound(4)))
 try:tail()
 except Exception as e:print(e)
