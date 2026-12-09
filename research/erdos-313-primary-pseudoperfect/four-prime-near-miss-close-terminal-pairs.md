# Excluding close terminal prime pairs across the entire first-gap range

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). At the [near-miss port](four-prime-near-miss-three-prime-divisor-inversion.md), (V,h)=(437643206742,1889), this excludes any sorted three-prime finish whose last two primes differ by at most 80. It does not impose either earlier small-defect bound and does not exclude larger differences.

Let a<b<s be the three primes, j=ha−V, U=Va, B=(b+s)/2, and m=(s−b)/2. The two-prime norm identity gives

    (jB−U)²−j²m²=U²+j.

Since jb−U>0, this implies w=jB−2U>0 and

    w(2U+w)=j+j²m².

The reciprocity condition at this port gives j≡1 and a,b,s≡3 mod 4. Thus m is positive even, and w≡3+m mod 4 because B=b+m and 2U≡0 mod 4. In particular the final prime difference must be a positive multiple of four.

The initial ordering implies j≤2V. Since U=V(V+j)/h, one has

    w < j(1+jm²)/(2U) ≤ h/(3V)+(2h/3)m².

Because h/(3V)<1/3 and the other term has denominator at most 3, the integer w is at most floor(2hm²/3). This bound is independent of the size of the two terminal prime values. Substituting for U and rearranging gives a quadratic in j:

    h m² j² + (h−2Vw)j − w(2V²+h w)=0.

A necessary integer discriminant is

    D_m(w)=h²+4Vh(2m²V−1)w+4(V²+h²m²)w².

Thus a short bound on the prime difference turns the search over all first primes and possible divisors into a bounded **square test**, without factoring any large norm. This transformation applies to analogously sorted odd prime finishes for other even ports when the appropriate congruences are substituted. The numerical exclusion below uses this port's mod-4 restrictions.

## Exact certificate for terminal difference ≤80

For m=2,4,...,40, run through the w classes just described. Of 3,614,289 pairs (m,w), 4,538 survive twelve square residue filters, and **none** has square D_m(w). This conclusion does not depend on checking if the recovered denominators are prime.

~~~python
from math import isqrt
V,h=437643206742,1889
mods=[64,3,5,7,11,13,17,19,23,29,31,37]
sq=[{x*x%q for x in range(q)} for q in mods]
pairs, survivors=0,0
for m in range(2,41,2):
    A=h*h
    B=4*V*h*(2*m*m*V-1)
    C=4*(V*V+h*h*m*m)
    coeff=[(A%q,B%q,C%q) for q in mods]
    for w in range((3+m)%4,2*h*m*m//3+1,4):
        pairs+=1
        if any((a+(w%q)*(b+(w%q)*c))%q not in S
               for q,(a,b,c),S in zip(mods,coeff,sq)):
            continue
        survivors+=1
        D=A+B*w+C*w*w
        assert isqrt(D)**2!=D
assert (pairs,survivors)==(3614289,4538)
~~~

The separate first-gap and terminal-defect bounds remain useful outside this close-pair range. The outstanding case includes prime differences over 80 with both earlier defect thresholds exceeded.
