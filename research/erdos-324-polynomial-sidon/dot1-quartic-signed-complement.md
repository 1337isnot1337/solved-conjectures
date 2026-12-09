# The square-leading displacement class is empty

Partial for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). In an actual nonnegative-input collision of f(x)=x⁴+2x with reduced cube gap ratio (u/v)³, the second displacement k can never have 6Qk a positive square. This supersedes the bound for that class in [the previous checkpoint](dot1-quartic-square-leading-displacement.md). It does not rule out the other classes.

Use [the established notation](dot1-quartic-cube-ratio-divisor.md), with a=u⁸, b=v⁸, S=a+b, D=a−b, Q=a²+ab+b², C=4(u³−v³), T=DU−bz>0, N=z(3U²+3Uz+z²)−C=B²T, and R=Qz³−CD². Since the first doubled midpoint X is at least its gap Bu³, U=uX≥Bu⁴.

## The collision always uses the plus root

The discriminant square root with sign given by the actual midpoint is w=6zU+3z²−DB². If w≤0, then z≤DB²/(6U)≤DU/(6a), so z/U≤1/6 and bz/(DU)≤1/6. Substituting B²=N/T gives

    DB² ≤ zU(3+3/6+1/36)/(1−1/6) = (127/30)zU < 6zU,

contradicting w≤0. Therefore W=|w|=w in the definition k=D²B²−3Sz²−DW.

The previous divisor identity D²N−R=3zT(DU+az) now identifies the *actual* complement of T:

    k = 2D²B²−6z(DU+az),
    kT = 2R.

This exact relation also gives a sieve of all not-yet-excluded classes: for every prime p∤6QCD with p≡1 mod 3, p|k only if CD²/Q is a cubic residue modulo p. This test does not by itself determine k.

## The cyclotomic obstruction

Let E=u⁸−u⁴v⁴+v⁸ and F=u⁸+u⁴v⁴+v⁸, so Q=EF. The earlier order-24 argument gives gcd(E,6CD)=1. Also gcd(E,F)=1 since F−E=2u⁴v⁴ and gcd(E,2uv)=1. Hence gcd(E,2R)=1 for every z, and kT=2R forces gcd(E,k)=1.

By [Pocklington's classical theorem, also stated by Cohn on p. 5](https://www.mscand.dk/article/download/11988/10004#page=1), integers r,s with rs(r²−s²)≠0 never give a square r⁴−r²s²+s⁴. Apply this with r=u², s=v². Thus E has a prime to odd valuation, and that prime has the same odd valuation in 6Qk (if k>0) by the coprimality already proved. This is the contradiction.

The exact arithmetic reproducer checks 13,413 primitive pairs and verifies the signed-complement identity on 80,478 rational-scale tuples. These tests are separate from the all-ratio proof.
