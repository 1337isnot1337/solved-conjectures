from eframe import *
def rotate(parent,child,arms=False):
 h,n,t = parent.h,child.h,parent.t
 md = parent.model
 m,avg=parent.moment,parent.avg
 def side(a,p,x):
    f=2*(a+x)>h
    b=h-a-x if f else a+x
    return (b,p),x,f
 @cache
 def lift(i):
    a,p=i
    if i==E:return [(H if h==7 else Q,1,h==7,1)]
    if i==I:return [(I,0,False,1)]
    parts=[]
    for x in (0,1):
        k,_,f=side(a,p,x)
        if k not in parent.fields:return []
        parts.append((k,x,f,-1 if p=="M" and f else 1))
    return parts
 def joint(i,j,l):
    result=Form()
    for u,x,f,v in lift(i):
        for w,y,g,z in lift(j):
            b=l+x*y
            if f:b=j[0]+y-b
            if g:b=u[0]-b
            result+=v*z*m(u,w,b)
    return result
 def tagged(i,k):
    return sum((v*m(k,u,1-x if f else x) for u,x,f,v in lift(i)),Form())
 base=[i for i in child.fields if i[1]!="B" and lift(i)]
 for i in base:
    md.eq(child.avg(i)-joint(i,I,0)+tagged(i,S))
 for a in child.sizes:
    if not lift((a,"U")):continue
    j=(a,"B")
    k,_,f=side(a,"B",1)
    u,v,w=avg(S),avg(j),avg(k)
    uv=m(S,j,0)
    uw=m(S,k,0 if f else 1)
    vw=m(j,k,0 if f else a)
    hit=parent.p-child.p+child.avg(j)-u-v-w+uv+uw+vw
    md.ge(hit,uv-hit,uw-hit,vw-hit,u-uv-uw+hit,v-uv-vw+hit,w-uw-vw+hit)
 @cache
 def lost(i,j,l):
    return joint(i,j,l)-child.moment(i,j,l)
 for r in range(max(child.sizes)+1):
    keys=[i for i in base if admissible(n,r,i)]
    if not keys:continue
    mat=table(keys,lambda i,j:integrated(n,r,i,j,lost))
    mult=[inverse_norm(n,i[0],r)for i in keys]
    if not r:
        for k in [T]:
            extra=[tagged(i,k)for i in keys]
            for row,value in zip(mat,extra,strict=True):
                row.append(value)
            mat.append(extra+[m(k,k,1)])
            mult.append(1)
    md.psd((n,r,"rot"),mat,mult)
    for i,j in combinations_with_replacement(base[1:],2):
        if r>min(i[0],j[0]):continue
        def parts(k):
            a,p=k
            if p=="M":return [field((a,"U"))+s*field(k)for s in (1,-1)]
            return [field(k)]
        for a,b in product(parts(i),parts(j)):
            md.ge(bilinear(lost,a,b,r))

