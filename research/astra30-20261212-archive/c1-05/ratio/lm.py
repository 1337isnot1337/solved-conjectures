exec(open("mgroup.py").read().split('for a in [.6775')[0])
def fixed(a,u,v,w):
 y=np.linspace(0,1,201)
 vs=np.array([u,u+1])[:,None]
 d=a-mu*vs-q*v
 H=lambda b:mu*g(vs*b)/vs+q*g(v*b)/v+d*g(w*b)/w**2
 c0=k/a-2*d/w**2+k*H(1)-mu*r/vs
 c1=k/a-2*d/w**2+H(1)-r
 c2=k/a-2*d/w**2+k*H(1)+np.min(H(y)-r*y,axis=1)[:,None]
 x=np.arange(0,101)/100
 z=np.stack((c0,c1,c2),axis=1).squeeze()
 ok=np.min(z[0][:,None]*x+z[1][:,None]*(1-x),axis=0)
 return round(ok.max()*a,5),x[ok.argmax()]
for a in [.92,.94,.96,.98,1.,1.02,1.04,1.06,1.1,1.2,1.3,1.4,1.5,1.55,1.6,1.65,1.7,1.725,1.75,1.8,1.85,1.9,2,2.25,2.5,2.8,3,3.2,3.5,4,4.5,5,6,7,8]:
 vs=[1,2,3,4,5,6,.645*a]
 best,z=max((fixed(a,u,v,w),(u,v,w)) for v in vs if v>=2*q*a-1e-7 for u in range(1,8) if a>=mu*(u+1)+q*v for w in range(4,14))
 print(a,round(best[0],4),float(best[1]),z,flush=True)
