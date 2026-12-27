# Interval certification (mpmath.iv) of the numerical constants used for A>=80.
import sys
from mpmath import iv, mpf
iv.dps=20
I=iv.mpf
def lo(x): return mpf(x.a)
def hi(x): return mpf(x.b)
pi=iv.pi
def sinh(x): return (iv.exp(x)-iv.exp(-x))/2
def cosh(x): return (iv.exp(x)+iv.exp(-x))/2
def h(b):   # (b/2)^2/sinh^2(b/2), decreasing; b>=0 a point
    return I(1) if b==0 else (I(b)/2/sinh(I(b)/2))**2
def g3(b):
    return I(2) if b==0 else 2*(I(b)/2)**3*cosh(I(b)/2)/sinh(I(b)/2)**3
def sinc2(t): return I(1) if t==0 else (iv.sin(I(t))/I(t))**2
def lcoth(y): return iv.log(cosh(y)/sinh(y))
Q=lambda a,b: mpf(a)/b
out=[]
def claim(name,ok,val=''):
    out.append(ok); print(('ok   ' if ok else 'FAIL ')+name,val); sys.stdout.flush()
part=sys.argv[1]
if part=='I':
    # interval certificate; constants at y1=1.5(1+1.5/160)
    y1=I(3)/2*(1+I(3)/320)
    c=(1/y1-iv.cos(y1)/iv.sin(y1))*3/y1; claim('(1/y-cot y)3/y <= 1.2',hi(c)<1.2,hi(c))
    s=I(0)
    for n in range(1,60): s+=1/(I(n)**4*(1-(y1/(pi*n))**2))
    s+=I(1)/(3*I(59)**3)*I('1.001'); k=90/pi**4*s; claim('k(y1) <= 1.29',hi(k)<1.29,hi(k))
    k=I('1.29')
    n=400
    tau=[I(i)/n for i in range(n+1)]
    H=[h(4*mpf(i)/n) for i in range(n+1)]
    S=[sinc2(mpf(3)*i/(2*n)) for i in range(n+1)]
    K1=sum((hi(S[i]*(H[i]-H[i+1])) for i in range(n)),mpf(0))/4   # upper bound of int kappa: sinc^2<= left value
    def q(al): # lower bound of (1/al) int min(t,al,1-t) kappa dt
        t=mpf(0)
        for i in range(n):
            m=min(mpf(i)/n,al,1-mpf(i+1)/n); t+=m*lo(S[i+1]*(H[i]-H[i+1]))
        return t/al/4
    claim('K1 bound',K1<0.14,K1)
    A=80; worst=0; wmid=0
    grid=[mpf(1)/100,mpf(1)/20]+[mpf(j)/20 for j in range(2,11)]
    prev=mpf(0)
    for al in grid:
        qe=q(al)-mpf('2.5')*K1/A
        chi=I(1) if prev==0 else (1-(1-I(prev))**5)/(5*I(prev))
        Bmin=80*(1-al)/al
        R=I('7.5')*(2*k/45)**2*chi**2*(1+2/I(Bmin))**8*iv.sqrt(I('0.4')*(1-I(prev))*(1+I(4)/160))/I(qe)**I('3.5')/A
        r=al/(1-al)
        mid=3*iv.sqrt(I('0.4')*A*(1+I(r)+I(4)/80)/(2*pi))*iv.exp(-I('1.125')*A*I(qe))
        worst=max(worst,hi(R)); wmid=max(wmid,hi(mid)); prev=al
        print('   alpha<=%.3f q=%.4f R=%.4f mid=%.5f'%(al,q(al),hi(R),hi(mid)))
    claim('R_I + mid_I <= 0.30',worst+wmid<mpf('0.30'),(worst,wmid))
if part=='II':
    n=600; b=[mpf(6)*i/n for i in range(n+1)]; H=[h(x) for x in b]
    dH=[lo(H[i]-H[i+1]) for i in range(n)]
    S4=[lo(sinc2(x/4)) for x in b]; S2=[lo(sinc2(x/2)) if x<=3.5 else 0 for x in b]
    n35=int(mpf('3.5')*n/6+mpf('1e-9')); assert b[n35]<=3.5
    I0=sum(hi(H[i]-H[i+1])*hi(sinc2(b[i]/4)) for i in range(n)); I1=sum(hi(H[i]-H[i+1])*hi(sinc2(b[i]/2)) for i in range(n35+1))
    def D0(p,S,N):
        M=max(mpf(4),2*p); t=mpf(0)
        for i in range(N):
            m=min(b[i],p,M-b[i+1]); t+=max(m,0)*S[i+1]*dH[i]
        return t
    # cumulative upper bounds for int h, int g3
    np_=240; pg=[mpf(i)/20 for i in range(np_+1)]  # up to 12
    HH=[mpf(0)];GG=[mpf(0)]
    for i in range(np_): HH.append(HH[-1]+hi(h(pg[i])+h(pg[i]))/40); GG.append(GG[-1]+hi(g3(pg[i]))/20)
    # crude left sums are upper bounds because h,g3 decrease
    worst=0; A=80; p1=mpf(1)/2
    c0=D0(p1,S4,n)/p1-I0*mpf('2.5')/A; R0=I(15)/72*4/A/I(c0)**I('3.5')
    c1=D0(p1,S2,n35)/p1-I1*mpf('2.5')/A; X=A*c1; mid=2*iv.exp(-I(X)/8)*min(mpf('.5'),2/X)*iv.sqrt(I(A)/(2*pi))
    print('   p<=1/2: R=%.4f mid=%.4f'%(hi(R0),hi(mid))); worst=hi(R0+mid)
    for i in range(10,np_):
        p,p2=pg[i],pg[i+1]; last=(i==np_-1)
        Hu=HH[i+1]; Gu=GG[i+1]
        if last: Hu,Gu=hi(pi**2/3),hi(pi**2)
        s2=min(p2/A,mpf(1)/40) if not last else mpf(1)/40
        corr=mpf('.002') if p2>5.86 else 0
        De=D0(p,S4,n)-mpf('2.5')*s2*I0-corr
        R=I(15)/72*I(Gu)**2*iv.sqrt(I(Hu))*I(s2)/I(De)**I('3.5')
        D1=D0(p,S2,n35)-mpf('2.5')*s2*I1-(mpf('.07') if p2>3.4 else 0); X=D1/s2
        mid=2*iv.exp(-I(X)/8)*min(mpf('.5'),2/X)*iv.sqrt(I(Hu)/(2*pi*s2))
        if i%10==0 or last: print('   p in [%.2f,%s]: R=%.4f mid=%.4f'%(p,'inf' if last else '%.2f'%p2,hi(R),hi(mid)))
        worst=max(worst,hi(R+mid))
    claim('R_II + mid_II <= 0.54',worst<mpf('0.54'),worst)
    claim('d(6) dominates h(4pi)',lo(iv.log(1+I(h(6))*sinc2(1.5)/4)/2)>hi(h(hi(4*pi))/8+mpf('1e-6')))
    claim('d(3.5) dominates h(2pi)',lo(iv.log(1+h(3.5)*sinc2(1.75))/2)>hi(h(lo(2*pi))/2))
    tail=lambda z:8*iv.exp(-2*I(z))*(I(z)**2/2+I(z)/2+I(1)/4)/(1-iv.exp(-2*I(z)))**2   # >= int_{2z}^inf h
    Hl=sum((lo(h(mpf(i+1)/500))/500 for i in range(1000)),mpf(0)); claim('H(2) >= 1.8',Hl>mpf('1.8'),Hl)
    claim('tail beyond 6',hi(tail(mpf('5.92')))<0.002,hi(tail(mpf('5.92'))))
    claim('tail beyond 3.5',hi(tail(mpf('3.455')))<0.07,hi(tail(mpf('3.455'))))
if part=='Delta':
    n=60
    def dlow(z1,w1): # lower value of d at right end (zeta=z1,w=w1), zeta>0
        return iv.log(1+(iv.sin(I(3)/2*z1)/sinh(I(w1)*z1))**2)/2
    m=mpf(10)
    for j in range(60):
        w0,w1=mpf(1)/2+mpf(3)*j/120,mpf(1)/2+mpf(3)*(j+1)/120
        zmax=min(mpf('1.02'),2/w0-1+mpf('.02'))
        i=0
        while mpf(i)/n<zmax:
            z0,z1=mpf(i)/n,mpf(i+1)/n; m=min(m,lo(dlow(z1,w1)-lcoth(I(w0)*(1+z0)))); i+=1
    claim('Delta_I >= 0.18 for 1/2<=w<=2',m>mpf('0.18'),m)
    m=mpf(10)
    for i in range(int(1.02*400)+1):
        z0,z1=mpf(i)/400,mpf(i+1)/400; m=min(m,lo(dlow(z1,mpf(1)/2)-lcoth((1+I(z0))/2)))
    claim('Delta_I >= 0.37 for w=1/2',m>0.37,m)
    def delta(w0,p2):
        m=mpf(10); bmax=min(mpf('3.15'),p2*(1+mpf(3)/160)); n=60
        for i in range(n):
            b0,b1=bmax*i/n,bmax*(i+1)/n
            d=iv.log(1+(iv.sin(I(b1)/2)/sinh(I(b1)/2))**2)/2; m=min(m,lo(d-lcoth(I(w0)+I(b0)/2)))
        return m
    worst=mpf(0); A=80; ps=[mpf(1)/2]+[mpf(1)/2+mpf(j)/20 for j in range(1,54)]
    d=delta(mpf(7)/4,mpf(1)/2); v=hi(2*pi*(A+7)/4*iv.sqrt(A/(2*pi))*iv.exp(-A*I(d))); worst=max(worst,v); print('   p<=1/2 delta %.4f rel %.2e'%(d,v))
    mind=d
    for p0,p1 in zip(ps,ps[1:]):
        d=delta(max(mpf(1),2-p1/2),p1); mind=min(mind,d); v=hi(2*pi/I(p0)*iv.sqrt(A/(2*pi))*iv.exp(-A*I(d))); worst=max(worst,v)
    claim('outer A, case II <= 0.04, delta >= 0.0735',worst<0.04 and mind>mpf('0.0735') and ps[-1]>3.1416,(worst,mind))
if part=='outerB':
    A=80;N=82
    G=lambda x:(1-iv.exp(-x))/x
    e=iv.exp
    def cell(n0,n1,wmin):
        a=lambda k:1-2*e(-2*k*I(wmin)) if k%2 else I(1)
        gl=lambda k:lo(I('0.9995')*G(I(k)*n1)); gu=lambda k:hi(G(I(k)*n0)) if n0>0 else mpf(1)
        U=lambda k,P:hi(I('1.004')*(I(n1)*(1+e(-k*I(n0)))+P*e(-k*I(n0)))/(k*(I(n0)**2+P**2)))
        eps=mpf('.003')*gu(5); t3=hi(2*e(-6*I(wmin))/3)*gu(3); E=lambda k:hi(e(-k*I(n0)))
        al=[None]+[lo(a(k)) for k in range(1,5)]
        z={}
        z['1a']=(sum((al[k]*gl(k)-U(k,pi))/k for k in range(1,5))-eps,mpf(2))
        z['1b']=(sum(al[k]*gl(k)/k for k in range(1,5))-eps,mpf('4.1')+mpf('8.34'))
        z['23']=(al[1]*gl(1)+(gl(2)-mpf('.3423')*E(2))/2-t3-eps,mpf('7.8'))
        z['4a']=((al[1]+mpf('.6366'))*gl(1)-t3-eps,mpf(4))
        if n1<=1.5:
            z['4b']=(al[1]*gl(1)-mpf('.2231')*E(1)+(gl(2)-U(2,pi/2))/2+(al[3]*gl(3)-mpf('.2774')*E(3))/3+(gl(4)-U(4,pi/2))/4-eps,2*hi(a(1))+mpf('6.34'))
        else: z['4b']=(al[1]*gl(1)-mpf('.2231')*E(1)-t3-eps,mpf(4))
        return z
    def run(name,nus,wfun,pref,cost,first):
        worst=(mpf(-10**9),None); minl=mpf(10)
        for n0,n1 in nus:
            z=cell(n0,n1,wfun(n0)); lp=hi(iv.log(pref*iv.sqrt(I(A))*N*(I(A+4) if n0==0 else 1/I(n0))))
            for key,(l,c) in z.items():
                l2=l-cost(n1); net=l2*N-c-lp; minl=min(minl,l2)
                if -net>worst[0]: worst=(-net,(key,float(n0),float(l2)))
        claim(name,worst[0]<-3.0 and minl>0.05,(worst,minl))
    step=mpf(1)/50
    cells=lambda a,b:[(a+(b-a)*j/int((b-a)/step+1),a+(b-a)*(j+1)/int((b-a)/step+1)) for j in range(int((b-a)/step+1))]
    half=lambda n:mpf(1)/2
    run('I-a',cells(mpf(0),mpf('1.025')),half,I('2.28'),lambda n:(mpf('1.05')+n)/24,1)
    run('I-b and II, nu<=2.05',cells(mpf(0),mpf('2.05')),lambda n:max(mpf(1)/2,mpf('.4878')*n),I('9.1'),lambda n:0,1)
    run('II, 2.05<=nu<=3.13',cells(mpf('2.05'),mpf('3.13')),lambda n:max(mpf(1),mpf('.4878')*n),I('5.02'),lambda n:0,0)
    # nu>=3.13, units 1/(2s)>=40; every bracket is increasing in nu
    nu=I('3.13'); a1=1-2*e(-I('.9756')*nu); a3=1-2*e(-3*I('.9756')*nu); aa=[0,a1,I(1),a3,I(1)]
    base=sum((I('.9995')*aa[k]*(1-e(-k*nu))-I('.501')*(1+2*e(-k*nu)))/k**2 for k in range(1,5))-I('.003')/5
    full=sum(I('.9995')*aa[k]*(1-e(-k*nu))/k**2 for k in range(1,5))-I('.003')/5
    one=I('.9995')*a1*(1-e(-nu))-I('.2231')*nu*e(-nu)-I(2)/9*(1-a3)-I('.003')/5
    pref=iv.log(iv.sqrt(2*pi)*iv.sqrt(I('1.6450'))*I(80)**I('1.5'))
    for nm,l,c in (('1a',base,2),('1b',full,12.44),('23,4a,4b',one,7.8)):
        net=lo(40*l-c-pref); claim('II nu>=3.13 zone '+nm,net>3.0,net)
    s=I(1)/80
    e5=sum(I(2)/k*e(-k) for k in range(5,41,2)); claim('sum_{k>=5 odd} (2/k)e^{-k} <= 0.003',hi(e5)+mpf('1e-15')<mpf('0.003'),hi(e5))
    tot=I(0)
    for k in range(1,5):
        x=iv.sin(I(k)/5); tot+=(sinh(k*s)*2/(2*x**2)+cosh(k*s)/(2*x))/k
    claim('sum E_k(k/5)/k <= 4.1',hi(tot)<4.1,hi(tot))
    x=iv.sin(pi/8); claim('E_1(pi/8)<=1.4',hi(sinh(s)/x**2+cosh(s)/(2*x))<1.4); x=iv.sin(pi/4); claim('E_2(pi/4)<=0.76',hi(sinh(2*s)/x**2+cosh(2*s)/(2*x))<0.76)
if part=='Phi':
    # theta0 = int_{1/6}^{5/6} log(2 sin pi t) dt = (1/pi) sum_{n>=1} sin(n pi/3)/n^2 (Clausen), n mod 6 pattern
    N=20000; t=mpf(0); sg=[0,1,1,0,-1,-1]
    tot=I(0)
    for n in range(1,3001):
        if sg[n%6]: tot+=I(sg[n%6])/n**2
    # alternating blocks of three: remainder after 3000=6*500 terms lies in [0, 2/3001^2]
    th=(tot+I([0,2/mpf(3001)**2]))*iv.sqrt(3)/2/pi
    claim('theta0 <= 0.32310',hi(th)<mpf('0.32310'),hi(th))
    a=81
    L4=iv.log(4)
    b1=iv.log(I(2*a)/3)+I(2*a)/3+2; b2=iv.log(I('14.9')/a)+I('0.9694')*a; pre=iv.log(I((2*a+1)**2)/I('0.7'))-a*L4
    val=iv.exp(pre+b1)+iv.exp(pre+b2); claim('Phi/c at a=81 <= 2e-11',hi(val)<mpf('2e-11'),hi(val))
    claim('constant 14.9',hi(4*iv.sqrt(2)*iv.exp(I('0.4847'))/(1-iv.exp(-I('0.9694'))))<mpf('14.9'))
    claim('1.5*theta0<=0.4847',hi(th*3/2)<mpf('0.4847'))
    need=I('0.65')/(I(a*a+4*a)*iv.sqrt(I(a))); claim('min y / c > 2 Phi / c',lo(need)>2*hi(val),lo(need))
    rho=I('0.9694'); claim('ratio a->a+1 of Phi*a^2.5 bound < 1',hi(iv.exp(rho)/4*(I(165)/163)**2*(I(82)/81)*(I(82)/81)**3)<1)
    # case I remaining terms at A=80
    A=80; Bm=A*A+5*A+2; f=iv.sqrt(I('1.2')*I('2.05')*A/(6*pi))
    claim('outer A, case I',hi(pi/A*f*Bm*iv.exp(-I('0.18')*A))<mpf('0.001'),hi(pi/A*f*Bm*iv.exp(-I('0.18')*A)))
    claim('connectors',hi(f*iv.exp(-I('0.284')*A))<mpf('1e-8'))
    print('sup of -sin(Y)/Y:'); m=mpf(0)
    for i in range(3000,6300):
        y0,y1=mpf(i)/1000,mpf(i+1)/1000; m=max(m,hi(-iv.sin(I([y0,y1]))/I([y0,y1])))
    claim('-sin(Y)/Y <= 0.2173 on [3,6.3]',m<mpf('0.2173'),m)
print('ALL OK' if all(out) else 'FAILED')
