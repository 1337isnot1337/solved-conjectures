from math import prod
def kp(R):
    p=[1]
    for r in R:
        q=[0]*(len(p)+1)
        for i,u in enumerate(p):
            q[i]-=r*u
            if i:q[i-1]+=(100-i)*u
            q[i+1]+=(i+1)*u
        p=q
    return p
def test(R,a=12,b=23.5,c=3.5,d=22869):
    p=kp(R)
    full=prod(99-y for y in R)
    l=sum(x*y for x,y in zip(p,[1,0,0,231,2079,d]))
    t=p[2]+a*p[3]+b*p[4]
    ok=min(t,p[1]+7*t+c*p[4],p[3],p[4],p[5])>=0
    return (R,p,l,t,p[1]+7*t+c*p[4],full,full/l if l else 0,ok)
print(test([27,3,-1,-13,-17]))
for a in [0,7,12]:
    for b,c in [(0,0),(23.5,3.5),(43.5,3.5),(133.5,45.5)]:
        z=[test([27,s,s-4,t,t-4],a,b,c) for s in range(-9,24,4) for t in range(-17,s-4,4)]
        print(a,b,min((w for w in z if w[-1] and w[-2]>0),key=lambda w:w[-2],default=None))
