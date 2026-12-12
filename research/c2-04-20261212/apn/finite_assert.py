from fractions import Fraction as Q
# Each fraction is a loss measured in units of C>=1. log2 C <= C.
# We also have log2(4C)<=2C by concavity, since the slope at 1 is 1/log(2)<2.
# e < 11/4 by bounding the exponential tail after 1/4! by (1/5!)/(1-1/6).
assert sum([Q(1),Q(1),Q(1,2),Q(1,6),Q(1,24)])+Q(1,120)*Q(6,5)<Q(11,4)
assert Q(11,4)**16 < 2**24
L=1+2+24
assert L==27 and Q(4,3)**2<=2
s=1+1+Q(L,2)+Q(1,2);assert s<=16
K=33+9*2+4*L;assert K<=160
cosets=1+12*160
space=s+cosets
assert space<=1937 and space+1<=2000
eta=2*2000+1;assert eta<=4100
assert 4100+1+space<=6200
null=2; diff=null*2
firstkernel=null+diff*2; secondkernel=null+diff
prank=diff+firstkernel+secondkernel
square=2*diff
approx=2*(square+prank); assert approx==56
bias=2*4100+1+3*approx
assert bias<=8500
assert 8501<=2**14
slice_bound=5*8500+4*(14+1)+29;assert slice_bound<=45000
assert Q(26,25)**16 < 2 and 25<32 and Q(1,16)+5*45000<=226000
edge=firstkernel+2*diff+2*approx+45000;assert edge<=46000
high=226000+max(6200,46000)+1+Q(null,2);assert high<=273000
low=4101+approx+2*45000;assert low<=95000
assert Q(7,16)*2**20>273000+95000
print('Exact checks for L, size loss, doubling, coset loss, slice, edge and final exponents:', L,s,K,space,slice_bound,edge,high,low)
