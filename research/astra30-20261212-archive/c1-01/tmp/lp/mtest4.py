from uscalar import *
def model(x,n=41):
 ll=x.T
 l,v,d,J,C,h=ll[:6]
 e=h/l;r=.5+.5*e;T=l*v;k=l/v
 M=(1+d+J)*.5;P=M-J;L=.5-d-1.5*(gam*(1+l)+h);b=(M+P+L)/3;G=P-L
 a=M-1/3
 theta=1/3+d
 if len(ll)>6:al0,al1,be0,lowY=ll[6:10]
 else:al0=np.maximum(C,a);al1=a*0+1/3;be0=C;lowY=2*C
 i=lambda z:z[:,None]
 c0=np.minimum(np.minimum(1/3-al0,al1-a),(.33333333333334-a)/2)*(P<=b)
 tau=theta-c0
 B0=np.maximum(lowY,np.where(tau>=L,tau/2+C+np.sqrt(np.maximum(0,tau*tau+4*C*(C-L)))/2,tau))
 B0=np.maximum(B0,be0+al0*(al1-a<C))
 piK=np.where(al1-a<2*C,al0/k,(al0+(v*v-1)*C)/T)
 p0=np.maximum(B0/k,piK+be0/k)
 ccap=k*(1-r-e+np.minimum(C,L-C)/T)
 Dm=np.minimum(C-d,np.minimum(1/3+C,ccap)-tau)
 dd=np.maximum(0,2*C-L+(al0-C)*np.maximum(0,1-(al1-a)/C)+(np.maximum(be0,B0-al1)-C)*np.maximum(0,1-Dm/C))
 spill=(1+1/v)*(C-dd)-d-h; epsp=(C-dd)/T-e;epsn=C-dd-d
 # K+Beta and S 
 piS=np.maximum(piK-epsp,(al0-epsn)/k);nuS=al0-epsn
 xs=np.maximum(l*piK+al0-spill,(1+v)*nuS)/(1+l)
 xsum=np.maximum(xs+(1+v)*be0/(1+l),(B0*(1+v)-spill)/(l+1))
 deltaMu=d-v*h
 mspill=np.minimum(spill,deltaMu/np.maximum(1.e-10,v-1))
 xs=np.maximum(xs,((1+v)*np.where(al1-a<2*C,al0,C)-mspill)/(l+1))
 xsum=np.maximum(xs+(1+v)*be0/(l+1),((1+v)*B0-mspill)/(l+1))
 # local error 
 p=(l*r+P)/(1+l);D=(l*r+M)/(1+l)
 u=(M-L)/(2*(1+l));g=G/(2*(1+l))
 z=D+p-1;v0=u-z
 F=1-D-xs;A=p*z/2-(.5-p)**2-u*z
 error=np.maximum(0,spill/(1+l)*(1-D-xsum))
 s=i(np.minimum(F,A/u))*np.linspace(0,1,n)
 w=(i(A)-i(u)*s)/i(g)
 xp=s+i(z)
 m=xp-i(g)
 K0=-xp*i(v0)-i(p*z/2)
 nue=np.minimum(epsn,np.where(al1-a<2*C,deltaMu/np.maximum(v*v-1,1.e-10),epsn))
 sNu=np.maximum(al0-nue,C-nue)
 smax=(l*(r*d-e*M)+M-b-J*M-(1+1/v)*G*sNu)/((M-L)*(1+l))
 h0=np.minimum(s,i(smax))
 Nmax=np.minimum(2*h0,2*(i(F)-s))
 F1=i(F)-s+h0
 H1=K0+w*i(g)+w*np.maximum(0,m-i(g))+i(2*u)*h0*(i(F)-s)/np.maximum(1e-9,F1)
 n0=np.minimum(np.maximum(F1*(1-w/(4*i(u))),0),Nmax)
 H2=K0+w*i(g)+w*m+(i(u)-w/4)*n0-i(u/2)*n0*n0/np.maximum(1e-9,F1)
 H3=K0+w*i(g)+w*m+F1/i(2*u)*np.maximum(0,i(u)-w/4)**2
 mx=np.maximum(H1.max(1),H2.max(1));mx3=np.maximum(H1.max(1),H3.max(1))
 price=b-k*r+(k*r-L)*M-(1-L-k*(1-r))*L
 base=np.minimum.reduce([d-v*h,C-d,L-C-d,2/3-M,G,M-r,Dm-dd,
 1/3+C-B0,ccap-B0,T*(1-r)+M-1+d-v*h-B0*(v*v-1),
 (1-D)-xsum,1-r+epsp-p0,A/u,
 1-L-(1-r)*k-C*(1-1/v**2),k*r-L,T*(r*d-e*M)-M+b+J*M,T*(r*d-e*M)-G*al0])
 rho=k*r-L;eta=1-L-k*(1-r);W0=M-L
 frac=1-1/v**2
 extra=np.maximum(0,al0*(al1-a<2*C)-L+k*e)
 priceA=price-J*extra
 priceB=price-G*np.maximum(0,eta-frac/3)
 priceC=np.where((P<=b)&(al1-a<2*C),price-J*(1/3-L+k*e)+(J-G)*frac*(1/3-al0),priceA)
 mu1=d-v*h
 pay0=np.maximum(0,priceA)/W0
 pay1=np.maximum(0,np.minimum(epsn,(pay0+mu1/v**2)/np.maximum(frac,1e-10)))
 err2=np.minimum(error,np.maximum(0,1-D-xsum)*((1+1/v)*pay1+mu1/v)/(l+1))
 base=np.minimum.reduce([base,priceA-G*np.maximum(0,eta-frac/3)])
 ew=np.minimum(spill/(1+l),((1+1/v)*pay1+mu1/v)/(l+1))
 eprofit=i(ew)*np.maximum(0,i(1-D-xsum)-s)
 mx=np.maximum(H1+eprofit,H2+eprofit).max(1)
 mx3=np.maximum(H1+eprofit,H3+eprofit).max(1)
 err2*=0
 ineqB=np.where((P<b)&(al1-a<2*C),priceC,priceA)
 base=np.minimum(base,ineqB)
 return locals()
def report(ar):
 z=model(ar);print(len(ar))
 for b in [np.ones(len(ar),bool),z['base']>=-1e-7,(z['base']>=-1e-7)&(z['price']>=-1e-8)]:
  errors=z['err2'];xx=z['mx']+errors;xx3=z['mx3']+errors
  print(sum(b),sum((xx>=0)&b),sum((xx3>=0)&b),'worst',np.round(np.quantile(xx[b],[.5,.9,.99,1]),7),flush=True)
 ii=np.argsort(np.where(b,xx,-1))[-4:]
 for i in ii:print(np.round(list(ar[i,:5])+[z[y][i] for y in ['B0','xs','err2','mx','mx3','price']],6),flush=True)
if __name__=='__main__':
 for fname in ('gscan','last-gscan','post2'):
  ar=np.loadtxt(fname)
  report(ar)

