# Unequal weights do not rescue the aligned two-packet square

**Erdős #217, issue #1188. Partial obstruction.** The aligned horizontal two-packet profile from [the equal-weight argument](square-aligned-packet-pins.md) is impossible for any common positive packet weights $`p,q`$. This is an exact interval certificate over all real weights, not a test of finitely many sample weights. No diagonal caps are assumed.

Use the same aligned square and first-order offsets as in the equal-weight proof, but let both packets in every cloud have sizes $`pm+o(m)`$ and $`qm+o(m)`$, with $`p=1-q\ge q>0`$. We retain all internal and diagonal bands and the nonzero side offsets. Each retained exact color has all neighbors of a vertex in a single target packet; hence all pins have same-packet bases. Their combined upper bound, using at most two apices per base, is $`(4Q+o(1))m^2`$, where $`Q=p^2+q^2`$. The signed classes (the nonzero side and diagonal offsets) have total mass $`8pq\,m^2+o(m^2)`$, and all counted classes together have mass $`(6-2Q)m^2+o(m^2)`$. This follows by the independent packet products, with unordered edges internally. Using the original ranks instead of retained color sizes changes the totals by $`o(m^2)`$, since discarding $`o(m)`$ points costs only $`o(m)`$ edges per color.

At a signed color its two disjoint packet pairs each connect a small and a large packet. The total small-vertex capacity is $`6qm+o(m)`$ by the degree-three cap, so all signed colors lie in this rank prefix. Therefore $`8pq\le (6q)^2/2`$, or $`q\ge4/13`$.

For normalized rank $`r=j/m`$, set $`f(r)=(2r-4)_+`$. Across all counted ranks the pin floor is at least $`m f(r)`$ up to vanishing relative error, since there are at most $`4m+o(m)`$ vertices and $`\binom d2\ge d-1`$. The ratio $`f(r)/r`$ is increasing on the domain where it is nonzero and otherwise zero, so allocating the total rank mass to the lowest ranks gives baseline coefficient $`(\sqrt{12-4Q}-2)^2`$.

For the signed colors on each of their two vertex sides of sizes $`2qm+o(m)`$, $`2pm+o(m)`$, the degrees sum to the retained rank. The three bounds $`\binom d2\ge0,d-1,2d-3`$ give signed pin floor $`m[P(r,2q)+P(r,2p)]`$ where $`P(r,N)=\max(0,r-N,2r-3N)`$. Hence above the baseline one can add $`m h(r)`$ with $`h=P(r,2q)+P(r,2p)-f(r)`$. At price $`5/4`$ per unit signed rank mass, grant even the entire negative correction from the available rank range $`[0,6q]`$; this gives the following explicit lower bound on pin excess over the shared packet-base capacity:
```math
 (\sqrt{12-4Q}-2)^2+10pq-4Q
 +\int_0^{6q}\min\{0,P(r,2q)+P(r,2p)-f(r)-(5/4)r\}\,dr .
```
All errors are $`o(1)`$ in units of $`m^2`$, by the uniform per-color losses and Riemann sums. In particular $`j`$ need not be assumed to be ordered by physical length.

## Exact certificate

For each rational interval $`[l,u]\subset[4/13,1/2]`$, $`Q`$ is maximized at $`l`$, and $`pq`$ minimized there. The checker rounds the square root at that endpoint downward, valid before subtracting 2 and squaring because the rooted quantity remains above 2. For the integral, decrease both $`P`$ terms by replacing their second arguments with $`2u`$ and $`2(1-l)`$, respectively; then extend the interval to $`6u`$. The integrand is nonpositive, so both changes bound the integral from below. The resulting integrand is the negative clipping of a continuous piecewise linear function with breakpoints only at $`N,2N`$ for each $`P`$ and at $`2`$ for $`f`$. The code integrates each segment by a trapezoid or one clipped triangle. The rational lower bound over 10,000 intervals is $`1010999668447/1183000000000000>1/2000`$.

```python
from fractions import Fraction as F
from math import isqrt

def P(r,N):
    return max(0,r-N,2*r-3*N)

def correction(lo,hi):
    a,b=2*hi,2*(1-lo)
    R=6*hi
    cuts=sorted({v for v in [F(0),a,2*a,b,2*b,F(2),R] if 0<=v<=R})
    def g(r):
        return P(r,a)+P(r,b)-max(0,2*r-4)-F(5,4)*r
    s=F(0)
    for x,y in zip(cuts,cuts[1:]):
        u,v=g(x),g(y)
        if max(u,v)<=0:
            s+=(y-x)*(u+v)/2
        elif u<0:
            s+=(y-x)*u*(-u)/(2*(v-u))
        elif v<0:
            s+=(y-x)*v*(-v)/(2*(u-v))
    return s

def lower(lo,hi):
    Q=lo*lo+(1-lo)**2
    z=12-4*Q
    precision=10**6
    a=F(isqrt((z*precision**2).numerator//(z*precision**2).denominator),precision)
    return (a-2)**2+10*lo*(1-lo)+correction(lo,hi)-4*Q

N=10000
grid=[F(4,13)+(F(1,2)-F(4,13))*i/N for i in range(N+1)]
bounds=[lower(lo,hi) for lo,hi in zip(grid,grid[1:])]
assert min(bounds)>F(1,2000)
print(f'{N} intervals; exact minimum lower bound: {min(bounds)}')
```

This rules out all common positive weights for the stipulated two-packet square profile. It does not treat distinct weights across clouds, larger support, or the unrestricted conjecture.
