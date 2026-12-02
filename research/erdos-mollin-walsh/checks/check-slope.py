from fractions import Fraction

def coefficients(a, length):
    d=3*a*a-1
    b=[Fraction(a),1/Fraction(d)]
    for k in range(2,length+2):
        pairs=sum(b[i]*b[k-i] for i in range(1,k))
        triples=sum(b[i]*b[j]*b[k-i-j] for i in range(1,k-1) for j in range(1,k-i))
        b.append(-(3*a*pairs+triples)/d)
    ds=[(j+1)*b[j+1] for j in range(length)]
    bottom=[x/(6*j+1) for j,x in enumerate(ds)]
    top=[sum(b[i]*ds[j-i] for i in range(j+1))/(6*j+1) for j in range(length)]
    out=[]
    for j in range(length):
        out.append((top[j]-sum(bottom[i]*out[j-i] for i in range(1,j+1)))/bottom[0])
    return out

def mod(q,m):
    return q.numerator*pow(q.denominator,-1,m)%m

for p in (2,5,7,13,19):
    domain=p if p==2 else p*p
    m=p**3
    for a in ((0,) if p==2 else (0,1,-1)):
        b=coefficients(a,16)
        scale=Fraction(7*(3*a*a-1),domain)
        co=[0]+[mod(scale*b[j]*domain**j,m) for j in range(1,len(b))]
        def f(x):
            v=0
            for c in reversed(co):
                v=(v*x+c)%m
            return v
        vals=set(f(x) for x in range(m))
        assert len(vals)==m and all(f(x)%p==x%p for x in range(m))
    print(p,m,"residues per disk")
