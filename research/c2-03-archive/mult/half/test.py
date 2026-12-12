"""Independent integer checks of the cutoffs in half-small.md and half-large.md."""
from fractions import Fraction as Q
total=0
for q in range(16, 751):
    F=q*q
    C=((q+1)//2+5)*q-1
    assert F*2>2*C>F
    assert (F+q+1)*((q+1)//2+2)<C*q
    assert (F+q+1)*(q-1)>(F-q)*(q+1)
    assert F<(q+Q(5,2))*(q-2)
    assert 2+q/2 < q-2 and F+2*(q-2)*q > 2*F
    assert 2*(q-2)*q>F
    assert 2*F-3*C-q<F/2
    for b in range(1,q):
        B0=Q(F,2)+Q(12*q,7)-1
        cost=C+q-Q(F,max((b+1)//2,2))
        nxt=C-Q(F,(b+2)//2)
        if b*15<7*q:
            assert cost>=(q+Q(5,2))*(b+1),(q,b,cost)
        else:
            assert cost>=B0>F/2
            assert q+nxt+2*B0-F>C
            assert 2*q+cost-q+nxt>C
            assert F<(b+1)*q+b*nxt
            assert 2*F<C+b*q+(b-1)*nxt
        total+=1
print(total,"size comparisons passed")
