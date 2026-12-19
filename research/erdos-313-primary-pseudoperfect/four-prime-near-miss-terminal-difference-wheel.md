# Every terminal difference is locally possible, but none through 800 works globally

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This concerns the near-miss port (V,h)=(437643206742,1889), not arbitrary prefixes or the infinitude conjecture.

## All even half-differences pass all finite prime tests

Put the final candidates at b and s=b+2m, where m>0 is even, as required by the [reciprocity result](four-prime-near-miss-three-prime-divisor-inversion.md). To obtain local prime units solving the polynomial identity, choose b and set

    a=(Vbs+1)/(hbs−V(b+s)).

For each prime p≥7, choose b to avoid zeros modulo p of b, s, Vbs+1 and hbs−V(b+s). The sum of the degrees is at most six. None of these polynomials is identically zero: if p divides V, the third is constant 1 and the fourth is hbs, with h a unit; if p divides h, the fourth is a nonzero linear polynomial because p is odd and V is a unit. At any remaining p≥7 the leading terms make both nonzero. Lifting a permitted b and dividing by the unit denominator gives local unit a,b,s at any precision. At 3, V is divisible by 3 and it suffices to avoid b=0 and s=0. At 5, for m=0,1,2,3,4 respectively, the choices b=2,1,3,2,1 give units in all four tests. At 2 take b≡3 mod 4 so s≡3 mod 4 and the displayed quotient has a≡3 mod 4. This proves simultaneous congruence solvability for every finite modulus by CRT, without requiring that the p-adic choices agree as rational integers.

## Exact global exclusion through difference 800

The [quadratic square test](four-prime-near-miss-close-terminal-pairs.md) requires

    D_m(w)=h²+4Vh(2m²V−1)w+4(V²+h²m²)w²

to be a square at some positive w≡3+m mod 4 with w≤floor(2hm²/3). This is necessary for a sorted three-prime finish across the entire first-gap range.

The earlier scan through m=40 was accelerated by precomputing a wheel of permitted residues for 64,3,5,7,11,13. For fixed m the wheel is periodic modulo their product, so it generates all and only w satisfying those square-residue filters and the mod-4 condition, without inspecting every integer w. Twelve additional prime square-residue tests leave a much smaller list for exact integer square roots. The complete check with even m≤400 gives:

| Max half-difference m | (m,w) pairs before wheel | After wheel | After remaining residue tests | Squares |
| ---: | ---: | ---: | ---: | ---: |
| 100 | 54056889 | 4084477 | 1800 | 0 |
| 200 | 426095444 | 31170192 | 15525 | 0 |
| 300 | 1430949000 | 109324533 | 53391 | 0 |
| 400 | 3383450889 | 253967883 | 128484 | 0 |

Thus none of the locally possible terminal differences up through 800 actually occurs. This is not a conclusion about arbitrary larger differences.

### Replay

The following is an integer-arithmetic version of the wheel calculation (a compiled implementation is faster for the inner iteration).

~~~python
from math import isqrt
V,h=437643206742,1889
wheel=[64,3,5,7,11,13]
other=[17,19,23,29,31,37,41,43,47,53,59,61]
mods=wheel+other
squares=[{x*x%p for x in range(p)} for p in mods]
counts=[0,0,0]
for m in range(2,401,2):
    A=h*h
    B=4*V*h*(2*m*m*V-1)
    C=4*(V*V+h*h*m*m)
    bound=2*h*m*m//3
    r0=(3+m)%4
    counts[0]+=(bound-r0)//4+1
    allowed=[{r for r in range(p) if (A+B*r+C*r*r)%p in sq
              and (i!=0 or r%4==r0)}
             for i,(p,sq) in enumerate(zip(mods,squares))]
    residues,period=[0],1
    for p,good in zip(wheel,allowed):
        residues=[x+i*period for x in residues for i in range(p)
                  if x+i*period<=bound and (x+i*period)%p in good]
        period*=p
    for r in residues:
        for w in range(r,bound+1,period):
            counts[1]+=1
            if any(w%p not in good for p,good in
                   zip(other,allowed[len(wheel):])):
                continue
            counts[2]+=1
            z=A+B*w+C*w*w
            assert isqrt(z)**2!=z
assert counts==[3383450889,253967883,128484]
~~~
