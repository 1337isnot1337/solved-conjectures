# No zero-sum asymmetric slope triple at an even seed

Partial result for [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This follows the [rational slope reduction](four-prime-asymmetric-rational-reduction.md) and removes its entire S=0 branch for genuine even-seed specializations. Other asymmetric branches remain.

Work with y=t/d, x=y+1/2, D=y(y+1)=x²-1/4, and f_i=Q_i/alpha_i, Q_i=D+s_i*x+b_i monic. The positive rational weights alpha_i sum to 1 and satisfy sum alpha_i*s_i=0. A specialization at an even seed by odd primes forces d odd. By [the parity checkpoint](four-prime-asymmetric-two-adic.md), the polynomials have 2-adically integral coefficients, their constants are 2-adic units, and after reordering their leading coefficients a_f,a_g,a_h satisfy
```
a_f = 1 mod 4,  f_1 = 1 mod 4,
v2(a_g) = v2(a_h) = k >= 1.
```
Since alpha_i=1/a_i and s_i=(f_{i,1}-a_i)/a_i, this gives
```
s_f in 4 Z_2,  alpha_f in 1+4 Z_2,
v2(alpha_g)=v2(alpha_h)=-k,  alpha_g+alpha_h in 4 Z_2.
```

## A general valuation consequence

If either s_g or s_h has negative 2-adic valuation, both must have the same negative valuation -r: otherwise exactly one contribution to alpha_g*s_g+alpha_h*s_h would have negative least valuation, which could not cancel alpha_f*s_f. Writing their weighted sum as
```
alpha_g*(s_g-s_h) + (1-alpha_f)*s_h = -alpha_f*s_f
```
then yields v2(s_g-s_h) >= k+2-r. In particular
```
v2(s_g+s_h+s_f) = 1-r,
```
because s_g+s_h=2s_h+(s_g-s_h), whose first term has valuation 1-r, strictly below the valuation of the second and of s_f. Thus any zero-sum slope triple would have all its slopes 2-adically integral.

## Applying this to the interpolating parabola

Suppose all three slopes are nonzero and S=s_f+s_g+s_h=0. In the rational reduction b_i=u*s_i²+v*s_i+w. The u=1 branch was already excluded for positive weights. The necessary equations give u=1/2 and v=0 (since the slope product is nonzero). Conversely u=1/2 in that reduction forces S=0 because w=(1-u)sum alpha_i*s_i²>0 and w*S=2(2u-1)T.

At y=0, the constant of each actual polynomial is
```
f_i(0) = a_i * [ w+s_i(s_i+1)/2 ].
```
For f, the term s_f(s_f+1)/2 is even, and f(0) and a_f are units, so w is a 2-adic unit. For g, if s_g were 2-adically integral then s_g(s_g+1)/2 would be integral (one of consecutive 2-adic integers is even). The bracket would be integral and multiplication by a_g would make g(0) even, a contradiction. Hence s_g has negative valuation; by the general valuation consequence this forces S nonzero. This excludes S=0, equivalently u=1/2, at every even seed in the asymmetric branch. The centered branch with a zero slope was treated separately in [the centered obstruction](four-prime-centered-even-obstruction.md).

For a remaining asymmetric even-seed template, all slopes are nonzero, S is nonzero, and u is neither 1 nor 1/2. The required constant and prime specialization are still unresolved. This restriction is consistent with exact 2-adic existence in the unrestricted asymmetric branch.
