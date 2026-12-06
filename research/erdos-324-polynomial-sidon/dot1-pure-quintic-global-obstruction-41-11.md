# An everywhere locally soluble quintic ratio with no rational point

Partial checkpoint for [Erdős #324](https://www.erdosproblems.com/324), issue #1202, Erdős dot 1. This excludes the single width ratio $`41/11`$ for the pure fifth power candidate, using a global obstruction on a genus-three quartic. It does not prove any candidate Sidon.

Let $`q=(41/11)^5`$, and put $`P(W,Z)=5W^4+10W^2Z^2+Z^4`$. The curve $`qP(X,Z)=P(Y,Z)`$ is smooth and everywhere locally soluble by the [preceding exact local tests](dot1-pure-quintic-good-prime-tests.md) and [small-prime tests](dot1-pure-quintic-small-prime-tests.md): at 2 the width ratio is a unit; at 3 and 5 it reduces to 1; the only nonunit primes are 11 and 41, both 1 mod 5. Over the reals take $`x=X/Z`$ arbitrarily large and positive; the positive $`y=Y/Z`$ is asymptotic to $`q^{1/4}x`$, which permits the strict ordered-gap condition $`41(x+1)<11(y-1)`$.

Nevertheless the curve has no rational point. Use the third elliptic quotient from [the quotient note](dot1-pure-quintic-elliptic-quotients.md). Put $`A=(1-q)/5`$, $`a=(q+4)/5`$, $`c=q(4q+1)/5`$. For $`XY\ne0`$, let $`r=Y/X`$ and $`V=A(Z/X)^2+r^2-q`$. Then $`V^2=ar^4-2qr^2+c`$, and $`x_0=ar^2,\ y_0=arV`$ lies on $`y_0^2=x_0(x_0^2-2qx_0+ac)`$. With $`s=5\cdot11^5`$, scale $`x=s^2x_0,\ y=s^3y_0`$ to
```math
 E:\quad y^2=x(x^2-932937851362550x+25193025684646416623095050375625).
```
The square class of $`x`$ would have to be $`[a]=[256300891]`$.

## Rank and the entire descent image

PARI/GP 2.15.2 `ellrank(E,0)` gives $`[2,2,0,[P_1,P_2]]`$. The first two entries are unconditional lower and upper bounds per the [official function documentation](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank), not estimates from an L-value. The actual points are
```math
 P_1=(466468925681275,107936384654067926632500),\qquad
 P_2=\left(\frac{1283115682899353955789225}{1076627344},
 \frac{6158591452034550870294862855606006875}{35326296411328}\right).
```
There is exactly one rational 2-torsion point $`T=(0,0)`$ since the quadratic discriminant is negative. Therefore $`E(\mathbb Q)/2E(\mathbb Q)`$ has dimension three over $`\mathbb F_2`$. To see that the listed points and $`T`$ generate that quotient without relying on a full Mordell–Weil basis, use good reduction at 19 and 29. The reductions of $`P_1,P_2,T`$ are respectively $`(3,10),(4,6),(0,0)`$ at 19, and $`(24,20),(7,10),(0,0)`$ at 29. Direct enumeration at 19 (24 points) shows every sum using at least one of $`P_1,P_2`$ is outside the doubling image; at 29 (32 points) $`T`$ is outside the doubling image. Thus no nonempty subset sum belongs to $`2E(\mathbb Q)`$. The enumeration can be replicated by taking all pairs $`0\le x,y<p`$ satisfying the equation, adding the point at infinity, and forming their doubles using the chord-tangent law.

The square-class homomorphism sends the three generators to $`[451], [1], [974303235070273801]`$, respectively (at $`T`$ use the coefficient of $`x`$). Its entire image is represented by
```math
 \{1,\ 451,\ 2160317594390851,\ 974303235070273801\}.
```
The required class $`256300891=7\cdot11\cdot17\cdot23\cdot8513`$ is absent. Equivalently, multiplying the torsion class by the required class leaves the nontrivial class $`[41\cdot151\cdot163\cdot3767]`$, which is neither $`[1]`$ nor $`[451]`$.

For the exceptional axes: $`X=0`$ would give $`P(Y,Z)=qZ^4`$ with $`Z\ne0`$, impossible modulo 11 valuations. If $`Y/Z`$ is integral at 11, the left side after division by $`Z^4`$ has nonnegative valuation whereas $`v_{11}(q)=-5`$; otherwise the leading quartic term gives valuation divisible by 4. If $`Y=0`$, the same argument with $`q^{-1}`$ at 41 gives the contradiction. Finally $`Z=0`$ requires $`q`$ to be a fourth power, which it is not.

## Reproduction

```gp
E=ellinit([0,-932937851362550,0,25193025684646416623095050375625,0]);
r=ellrank(E,0); print(r); if(r[1]!=2 || r[2]!=2,error("Rank not certified"));
forprime(p=19,29,if(p==19 || p==29,
 F=ellinit([0,E.a2,0,E.a4,0], p);
 print([p,ellcard(F)])));
```
