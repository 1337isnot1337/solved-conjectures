import numpy as np
from scipy.optimize import differential_evolution as de
gam=1-2*1.4638772269613257/3
def pricecheck(ar, typ=0):
 l,v,d,J,C,h,al,c=ar.T
 e=h/l;r=.5+.5*e;T=l*v;k=l/v
 M=(1+d+J)*.5;P=M-J;L=.5-d-1.5*(gam*(1+l)+h);b=(M+P+L)/3
 G=P-L;W0=M-L; z=C/T; a=M-1/3
 # price first
 rho=k*r-L;eta=1-L-k*(1-r);mu=d-v*h;eps=mu/v**2
 price=b-k*r+rho*M-eta*L
 Delta=rho+eta-W0
 frac=1-1/v**2
 cheap=al-a<2*C;active=al-a<C
 extra=np.maximum(0,np.where(cheap,al,C)-L+k*e)
 cmin=(1-M)/v**2+frac*np.where(cheap,al,C)-L+k*e
 priceA=price-J*extra
 priceB=priceA-G*np.maximum(0,eta-frac/3)
 priceC=np.where((P<b)&cheap,price-J*(1/3-L+k*e)+(J-G)*frac*(1/3-al),priceA)
 aa=rho-c
 rate=np.maximum(aa/W0,c/np.maximum(.001,G))
 rt=np.maximum(0,rate-1)
 cr=price-rho*Delta+2*c*(aa-J)+2*aa*eps+2*rt*(price-J*c)-2*np.maximum(0,1-rate)*J*np.maximum(0,extra-c)
 # witness
 su=np.where(P<=b,np.minimum(1/3-al,al-a),0)
 t0=1/3+d-su
 lowY=np.where(t0>=L,t0/2+C+np.sqrt(np.maximum(0,t0*t0+4*C*(C-L)))/2,t0)
 A=np.maximum(2*C,lowY)
 be=np.maximum(C,A-al); At=np.maximum(A,np.where(active,al+be,A))
 p0=np.where(cheap,al/k,(al+(v*v-1)*C)/T)
 gap=r*d-e*M
 zz=np.minimum(C,L-C)
 cost=T*(1-r)+M-1+mu
 cap=1-r-e+zz/T
 amax=np.minimum.reduce([1/3+C,k*cap,cost/np.maximum(v*v-1,1e-10), (l*(1-r)+1-M+(1+1/v)*zz-d-h)/(1+v)])
 D=np.minimum(C-d,amax-t0)
 dA=np.where(active,np.minimum(al-a,D),np.minimum(al-a,C))
 dla=2*C-L+(al-C)*(1-dA/C)+(be-C)*(1-D/C)
 ds=np.maximum.reduce([np.zeros_like(C),2*C-L,dla])
 spill=(1+1/v)*(C-ds)-d-h
 epsp=(C-ds)/T-e;epsn=C-ds-d
 # min price and mark for K in S
 nue=np.minimum(epsn,np.where(cheap,mu/np.maximum(v*v-1,1.e-10),epsn))
 sn=al-nue
 ps=np.maximum(p0-epsp,sn/k)
 sx=np.maximum(l*p0+al-spill,(1+v)*sn)
 common=ps+e-z
 slope0=common-2*(al-C)/T
 mus=np.maximum((v*v-1)*sn,T*p0-al-mu)
 slope=np.maximum(slope0,(mus-mu)/T)
 qmin=np.maximum(L,1-T*(1-r)+(T*p0-al)+(v*v-1)*be-mu)
 Gslack=gap-G*al/T;Bcap=be/k
 capind=l*(1-r)+1/3-(2/3-M)/v
 pvmin=((1+v)*be+sn-1/3)/l
 xp=capind-sx-(1+v)*be
 high=np.minimum(Gslack-J*np.minimum(slope,Bcap),Gslack-(J-G)*Bcap)
 sl=np.minimum(slope,np.maximum(pvmin,Bcap))
 low=np.minimum(np.minimum(xp,J+L-qmin),Gslack-np.maximum(0,qmin-L)*np.maximum(0,sl))
 xmax=l*(1-r)+1-P
 mov=xmax-sx-(1+v)*be-(1+1/v)*np.maximum(sn-C,0)
 movp=2*l*(1-r)+1 - 2*l*(ps+Bcap)-al-2*(sn+be)-np.maximum(sn-C,0)/v
 mov=np.minimum(mov,movp)
 skip=np.minimum(Gslack-G*.5*np.maximum(0,sl),J-.5*G)
 # Gap refinement V
 rhov=np.maximum(0,(1+1/v)*(be+sn-1/3))
 gmin=np.maximum(qmin-L,G/2)
 need=gmin*slope-Gslack
 ad=np.maximum(0,need/np.maximum(1.e-8,slope-np.maximum(pvmin,Bcap)))
 # cap
 avcost=np.minimum.reduce([price-J*c-rhov*ad, cr-2*np.maximum(0,1-rate)*rhov*ad, J-ad])
 skip=np.minimum(skip,avcost)
 low=np.minimum(low,np.maximum(mov,skip))
 pairs=1-r-Bcap-2*np.maximum(0,sn-C)/l
 # necessary
 ex=np.maximum(low,high) if typ==0 else (low if typ<=2 else high)
 if typ==1:ex=np.minimum(low,mov)
 if typ==2:ex=np.minimum(low,skip)
 tests={'pairs':pairs,'C':C-d,'C2':L-C-d,'mu':mu,'al':al-a,'alC':al-C,'atu':1/3-al,'G':G,'M':2/3-M,
  'rho':rho,'eta':eta-frac*C,'price':price,'pB':priceB,'pC':priceC,'cmin':c-cmin,'cpos':c,'csm':aa,'cD':Delta+eps-c,'cJ':price-J*c,'cr':cr,
  'amax':amax-lowY,'dd':D-ds,'cap':1-r+epsp-p0-Bcap,'cost':cost-(v*v-1)*be-T*p0+al,
  'scap':l*(1-r)+1-M-sx-(1+v)*be,'gg':Gslack,'qmin':1-sn-be-qmin,'mean':T*gap-M+b+J*M,'exc':ex}
 base=np.minimum.reduce(list(tests.values()))
 return locals()
def cand(x,hm=0):
 l,v,dd,j,f,h0,y,c0=x
 d=v*gam+dd;h=gam+hm*h0*(d/v-gam)
 L=.5-d-1.5*(gam*(1+l)+h)
 C=d+np.maximum(0,L-2*d)*f
 J=j*(1/3-d)
 M=(1+d+J)*.5
 al=M-1/3+(2/3-M)*y
 c=c0*np.maximum(0,.5*l/v*(1+h/l)-L)
 return np.array([l,v,d,J,C,h,al,c]).T
def trial(x,typ,hm,report=False):
 ar=cand(x,hm)
 z=pricecheck(ar,typ)
 if report:
  print('ar',np.round(ar[0],7),flush=True)
  print(' '.join(k+'='+str(round(z[k][0],7))for k in ('M','L','G','a','rho','eta','c','price','D','ds','be','sn','high','low','mov','skip')),flush=True)
  print(' '.join(k+'='+str(round(v[0],7))for k,v in z['tests'].items()if v[0]<.0005),flush=True)
 return -z['base']
if __name__=='__main__':
 results=[]
 for j in range(27):
  hm=(j//3)%2; typ=j%3+1
  b0=[(1.25,2.9),(1.25,2.9),(0,.033),(0,1.),(0.,.55),(0,1.),(0,1.),(0,1.)]
  if 6<=j<12:b0=[(1.1,1.8),(1.,1.9),(0,.03),(.7,1.),(0,.25),(0,1.),(.85,1.),(0,.3)]
  if 12<=j<18:b0[3]=(.50,1.)if typ!=3 else (0,.50)
  if j>=24:b0=[(1,5.5),(1,4.),(0,.08)]+[(0,1.)]*5
  sol=de(trial,b0,args=(typ,hm),seed=j+423,vectorized=True,updating='deferred',tol=.0003,popsize=14,maxiter=230,polish=False)
  print('round',j,typ,hm,round(sol.fun,8),flush=True);trial(sol.x[:,None],typ,hm,True)
  results.append([sol.fun,typ,hm,*cand(sol.x[:,None],hm)[0]])
  np.savetxt('prcands4',results)

