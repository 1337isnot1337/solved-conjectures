# Gap primes block the explicit mod-91 switching cycle

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). The [previous checkpoint](four-prime-template-crt-loops.md) gave a local cycle modulo 91 for B=(5,569,25) and C=(5,381,285109). Neither switch is possible as a pair of integral steps, even before primality. This does not treat other libraries, and poses no obstruction to the original conjecture outside this route.

Write t -> D -> V -> Z -> W for the nested map with gaps d,h,c:

    D=t(t+d),   V=D(D+h)/d,   Z=V(V+c)/h,   W=Z(Z+1)/c.

In an integral extension the candidate quotients (D+h)/d, (V+c)/h and (Z+1)/c are integers. Thus at a prime ell dividing one gap, test the corresponding numerator before dividing. This test is meaningful for the intermediate values preceding that division if the earlier gaps are units at ell. If the preceding template has good reduction at ell, its output is in the finite-field image, regardless of whether the preceding step could actually be realized over the integers. A disjointness certificate between this image and the set allowed by the next division rules out that switch.

## B followed by C is impossible

At ell=11 the first two gaps of C are units, but its last gap 285109 is divisible by 11. Thus C requires Z≡−1 mod 11. The only residues t satisfying this test are 1,5,7,10. In contrast, the output residues of B at inputs 0 through 10 are

    0, 0, 0, 8, 0, 0, 0, 2, 3, 3, 2.

There is no overlap. Independently, at ell=127, which divides the middle gap 381 of C, the condition V+285109≡0 permits exactly 22,32,90,100; none belongs to the 32-element image of B modulo 127.

## C followed by B is impossible

At ell=569 the middle gap of B is divisible by ell and C has good reduction. The condition V+25≡0 for B permits just 36 and 528; neither is in the 153-element image of C. The same tests include input residue 0, which fails each required numerator test, so there is no exceptional path through zero.

The exact finite arithmetic for all three disjointness certificates is:

~~~python
B = (5,569,25)
C = (5,381,285109)

def prefix(t, gaps, p):
    d,h,c = gaps
    D = t*(t+d) % p
    V = D*(D+h)*pow(d,-1,p) % p
    return V

def output(t,gaps,p):
    d,h,c = gaps
    V = prefix(t,gaps,p)
    Z = V*(V+c)*pow(h,-1,p) % p
    return Z*(Z+1)*pow(c,-1,p) % p

for p,old,new,allowed_expected,image_count in [
    (11,B,C,[1,5,7,10],4),
    (127,B,C,[22,32,90,100],32),
    (569,C,B,[36,528],153),
]:
    image = {output(t,old,p) for t in range(p)}
    d,h,c = new
    allowed = []
    for t in range(p):
        V = prefix(t,new,p)
        test = V+c if h % p == 0 else V*(V+c)*pow(h,-1,p)+1
        if test % p == 0:
            allowed.append(t)
    assert len(image) == image_count
    assert allowed == allowed_expected
    assert not image.intersection(allowed)
~~~

Consequently any valid word over {B,C} is constant. Modulo 7 each single-template map takes every nonzero residue to 0 within two iterations (B: [0,5,0,0,0,0,0]; C: [0,0,0,1,1,1,1]). Combining the certificates, any t≥7 not divisible by 7 permits at most one consecutive genuine prime step from the whole library. This is strictly stronger for this library than the old joint good-prime test, which admitted an infinite alternating path. Seeds divisible by 7 and other templates remain outside this exclusion.
