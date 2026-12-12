from eframe import *
from hull import seven

def bands7(fr):
 md=fr.model
 options=seven()
 labels=fr.fields
 G=(S,T,B,U)
 sums={}
 for q,rows in options.items():
    V=[variable("7state",q,*r)for r in rows]
    md.ge(*V)
    def ex(j):
        return combine(V,[v[j] for v in rows])
    mass=sum(V)
    b,d,g,w=map(ex,range(4))
    b2=combine(V,[v[0]**2 for v in rows])
    s=7-q
    @cache
    def pair(i,j,l):
        if i>j:return pair(j,i,l)
        if i==I:
            if j==I:return mass
            if j==S:return F(s,7)*mass
            if j==B:return F(1,35)*b
            if j==T and s==0:return Form()
        if i==S:
            if j==B:
                return F(1,105)*(3*b-g)if l else F(1,140)*((s-3)*b+g)
            if j==S:return F(s,7)*mass if l else F(s*(s-1),42)*mass
            if j[0]==1:
                return pair(I,j,0)if l else F(s-1,6)*pair(I,j,0)
            if not l:return F(s,4)*pair(I,j,0)-F(3,4)*pair(i,j,1)
            if s in (0,7):return F(s,7)*pair(I,j,0)
        if i==B and j==B:
            return [F(1,70)*d,F(1,630)*(b2-b-2*d-2*w),F(1,210)*w,F(1,35)*b][l]
        if i==B and l==3:return pair(I,j,0)
        return variable("7pair",q,i,j,l)
    def prod(i,j,l):return bilinear(pair,i,j,l)
    for r in range(4):
        keys=[i for i in labels if i[0]>=r]
        md.mat(7,r,("seven",q),keys,lambda i,j:integrated(7,r,i,j,pair))
    lo=rows[0][0]
    for a in fr.sizes:
        i=(a,"B");j=(a,"U")
        y=pair(I,j,0);p=pair(I,i,0);z=pair(j,j,a)
        md.ge(y-p,z-3*y+2*p,(N-1)*(y-p)-z+y)
        for f in fr.flags[a]:
            mu=prod(field(I),f,0)
            md.ge(mu,35*combine((prod(field(B),f,l)for l in range(min(a,3)+1)),forward(7,3,a)[0])-lo*mu)
            for c in fr.sizes:
                if c<a:continue
                for t in fr.flags[c]:
                    for l in range(a+1):
                        md.ge(prod(f,t,l))
            for l in range(min(a,1)+1):
                for j in range(min(a-l,3)+1):
                    k=a-l-j
                    if k>3:continue
                    md.ge(prod(field(S),f,l)+prod(field(B),f,j)+prod(field(B),f,k)-mu)
    for i,j in combinations_with_replacement(labels,2):
        for l in range(min(i[0],j[0])+1):sums[i,j,l]=sums.get((i,j,l),Form())+pair(i,j,l)
 for (i,j,l),v in sums.items():md.eq(v-fr.moment(i,j,l))

