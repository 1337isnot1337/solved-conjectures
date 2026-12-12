import math
y=1.4638772269613257
def test(D,P,x,verb=False):
 z=D+P-1;u=(D*2+P-y)/2;g=(P*2+D-y)/2;l=g/x;T=P*(D+1-P)-.5
 S=l*z*P+2*x*(u+l*u-l*z);C=T-2*x*u;mu=u*(1-l)-l*z
 # lower gap S-T + mu*N + l*u*N^2/P - F R
 if C<=0:return -C
 if verb:print('z,u,g,l,T,S,C,mu',z,u,g,l,T,S,C,mu)
 def res(v):
  K=v/((x-g+v)*(g+v))
  N=max(0,min(C/u,P-x,(K*(C+2*u*v)-mu)/(2*u*(l/P+K))))
  out=S-T + mu*N + l*u*N*N/P - K*(C-u*N)*(N-2*v)
  return out,v,N
 ret=min(res(g*i/80) for i in range(1,81))
 if verb:print(ret)
 return ret[0]
if __name__=='__main__':
 D=.53264706;P=.49822190;x=.07094347
 test(D,P,x,True)
 for a in [.05,.055,.06,.065,.068,.069,.070,.071,.072,.073,.074,.075,.080,.090,.10,.11]:
  test(D,P,a,True)
