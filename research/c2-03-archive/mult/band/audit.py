"""Exact comparisons in the gap theorem, including strict endpoints."""
def verify(q, a):
    F, D, C = q*q, (a-1)*q+1, (q-a)*q-1
    assert F>12*D and q>=13 and q>6*a and 6*C>5*F
    assert 5*(F+q+1)<7*C and 7*((q+1)//2+2)<5*q
    assert (F+q+1)*(q-1)>(F-q)*(q+1)
    assert 3*(F-2*D)>2*F and 4*F>3*F+12*D
    assert 2*(C+4*D)<2*C+F-4*D and 2*F<2*C+F-4*D
    assert F+4*D<2*C and F+3*D<2*C
    assert q-a+1>=max(12,a+3)
    assert q+1-8>=3 and q-a-1>=2
    assert F+2*(q-a-1)*q>2*F and D<(q-3)*q
    assert 3*F-4*D>0 and F-6*D>2*D and F-2*D>8*D
    assert 3*(F-2*D)>F and 6*(q+D)<3*F-6*D
    assert 2*(q+2*F-3*D)>3*F+2*D
    assert 3*(3*F-4*D)>8*F
    assert (q-a-2)*F+a*q+1+(q-1)*q < (q-1)*C+q

N=0
first=[]
for q in range(13,1501):
    for a in range(2,(q-1)//12+2):
        if q*q <= 12*((a-1)*q+1):continue
        verify(q,a)
        if q<=26:first.append((q,a))
        N+=1
print(N,'admissible parameters checked',first)
