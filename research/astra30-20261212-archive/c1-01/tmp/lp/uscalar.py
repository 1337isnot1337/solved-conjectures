from uscan import *
def acheck(x,n=100,branch=2,restrict=True,profile=False):
 p=params(x)
 l,v,d,J,C,h,e,r,T,k,M,P,L,b,a,t,s,H,theta,z,cut,B,cap,cost=[p[x]for x in 'l v d J C h e r T k M P L b a t s H theta z cut B cap cost'.split()]
 if a>1/3 or P<=L:return []
 G=P-L; zz=min(C,L-C)
 al=np.linspace(max(a,C),1/3,n)
 cheap=al-a<2*C; active=al-a<C
 su=np.minimum(1/3-al,al-a) if P<=b else np.zeros(n)
 t0=theta-su
 lowY=np.where(t0>=L,t0/2+C+np.sqrt(np.maximum(0,t0*t0+4*C*(C-L)))/2,t0)
 p0=np.where(cheap,al/k,(al+(v*v-1)*C)/T)
 bmin=np.maximum(lowY-al,C)
 top=max(2*C,B)
 be=np.maximum(bmin,top-al)
 gap=r*d-e*M
 aC=al-C
 base0=np.maximum(0,2*C-L)
 amax=min(1/3+C,k*cap,cost/max(v*v-1,1e-8), ((1+l)-(l*r+M)+(1+1/v)*zz-d-h)/(1+v))
 D=np.minimum(C-d,amax-t0)
 dA=np.where(active,np.minimum(al-a,D),np.minimum(al-a,C))
 dla=2*C-L+(al-C)*(1-dA/C)+(be-C)*(1-D/C)
 ds=np.maximum(base0,dla)
 spill=(1+1/v)*(C-ds)-d-h
 epsp=(C-ds)/T-e;epsn=C-ds-d
 # min price and mark for K in S
 ps=np.maximum(p0-epsp,(al-epsn)/k)
 sn=al-epsn
 sx=np.maximum(l*p0+al-spill,(1+v)*sn)
 # a given K outside B inside big set; K0 ignored in choosing bound
 common=ps+e-z
 slope=common-2*(al-C)/T
 qmin=np.maximum(L,1-T*(1-r)+(T*p0-al)+(v*v-1)*be-d+v*h)
 nuH=1-3*al
 Gslack=gap-G*al/T
 Bcap=be/k
 # Cauchy on paired nonZ
 mal=(al-C)/l
 mp=1-p0-z-Bcap
 mpr=np.maximum(mal/v,(mp-np.sqrt(np.maximum(0,mp*mp-4*mal*mal)))*.5)
 # paired mass S also lies in U off B
 ms=np.maximum(0,sn-C)/l; msmax=1-r-Bcap
 msc=np.maximum(ms/v,(msmax-np.sqrt(np.maximum(0,msmax*msmax-4*ms*ms)))*.5)
 mpr=np.maximum(mpr,msc+(mal-ms)/v)
 Zb=G*(z+mpr)
 # maximum lower independent threshold
 capind=l*(1-r)+1/3-(2/3-M)/v
 pvmin=((1+v)*be+sn-1/3)/l
 xp=capind-sx-(1+v)*be
 # high (or no high neighbor)
 high=Gslack-J*np.minimum(slope,Bcap)
 # optimal inequality along excess 
 high=np.minimum(high,np.maximum(gap-Zb-J*Bcap, high-np.maximum(0,qmin-L-J)*np.maximum(0,slope)+J*np.maximum(0,Bcap-slope)))
 # low with W high
 sl=np.minimum(slope,np.maximum(pvmin,Bcap))
 low=np.minimum(np.minimum(xp,J+L-qmin),Gslack-np.maximum(0,qmin-L)*np.maximum(0,sl))
 xmax=l*(1-r)+1-P
 # if g<=G/2 must have E
 mov=xmax-sx-(1+v)*be-(1+1/v)*(sn-C)
 movp=2*l*(1-r)+1 - 2*l*(ps+Bcap)-al-2*(sn+be)-(sn-C)/v
 mov=np.minimum(mov,movp)
 # exception avoiding move needs g>G/2
 skip=np.minimum(Gslack-G*.5*np.maximum(0,sl),J-.5*G)
 low=np.minimum(low,np.maximum(mov,skip))
 # No further constraint for the high branch without a high neighbor.
 base=[al-a,1/3-al,amax-lowY,D-ds,1-r+epsp-Bcap-p0,cost-(v*v-1)*be-T*p0+al,
   l*(1-r)+1-M+spill-l*p0-al-(1+v)*be,
   gap-Zb,mp-2*mal,msmax-2*ms,1-sn-be-qmin]
 base=np.minimum.reduce([w+0*al for w in base])
 both=np.maximum(low,high)
 yes=(base>=-1e-8)&(both>=-1e-8)
 if profile:
  ii=np.argmax(np.minimum(base,both));print('check',np.round(x[:5],5),'max',round(np.minimum(base,both)[ii],5),
   'valid',sum(yes),'low',sum((base>=0)&(low>=0)),'high',sum((base>=0)&(high>=0)),
   'al,be,D,ds,high,low,xp,mov,Gslack,slope',np.round([q[ii]for q in [al,be,D,ds,high,low,xp,mov,Gslack,slope]],4),flush=True)
 if restrict:
  if not any(yes):return []
  return [al[yes].min(),al[yes].max(),be[yes].min(),(al+be)[yes].min(),int(any((base>=0)&(low>=0))),int(any((base>=0)&(high>=0)))]
 return al,base,low,high
if __name__=='__main__':
 for x in np.loadtxt('gscan2'):
  acheck(x,601,profile=True)
 from collections import Counter
 st=time.process_time()
 for fname in ['gscan','gscan4']:
  good=[]; cnt=Counter()
  for j,x in enumerate(np.loadtxt(fname)):
   z=acheck(x)
   if z:good.append([*x,*z]);cnt[tuple(z[-2:])]+=1
  print(fname,j+1,len(good),cnt,round(time.process_time()-st,3),flush=True)
  np.savetxt('last-'+fname,good)

