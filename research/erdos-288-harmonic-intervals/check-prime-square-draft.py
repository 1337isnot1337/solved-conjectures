from fractions import Fraction
from math import comb, factorial
for K,den in [(6,5),(8,1),(11,1),(20,1)]:
    a=128*K
    N=2**a
    exp=2 if K==6 else K
    x=N**exp//den
    # Least integer H at least the exact real step
    l=1; r=N
    while l<r:
        h=(l+r)//2
        if (h**K*x)**2>=N**(2*K+3):r=h
        else:l=h+1
    H=l
    p=N//2+1
    j=range(2*K)
    w=[(-1)**i*comb(2*K-1,i) for i in j]
    v=[w[i]*i**(K-1) for i in j]
    assert all(sum(w[i]*i**s for i in j)==0 for s in range(2*K-1))
    assert all(sum(v[i]*i**s for i in j)==0 for s in range(K))
    mom=sum(v[i]*i**K for i in j)
    assert mom==-factorial(2*K-1)
    S=sum(Fraction(v[i]*x,(p+i*H)**2) for i in j)
    Q=Fraction((K+1)*x*H**K,p**(K+2))
    E=abs(S-(-1)**K*Q*mom)
    assert E<=4*Fraction(K+2,K+1)*Q*H*sum(abs(v[i])*i**(K+1) for i in j)/p
    assert E<Q/2 and Fraction(10*sum(map(abs,v)),N)<abs(S)<Fraction(1,2)
    print(K,mom, (E/Q).numerator.bit_length()-(E/Q).denominator.bit_length())

