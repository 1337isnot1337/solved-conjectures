# Linear-intercept obstruction and an exact projective test for three quadratics

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This concerns only the (1,2,2,2) polynomial construction.

## The branch u=0 cannot specialize at an even seed

Use the notation of the [slope reduction](four-prime-asymmetric-rational-reduction.md) and [zero-sum obstruction](four-prime-asymmetric-zero-sum-obstruction.md). In this branch b_i=v*s_i+w, with v=S/4, w=sum alpha_i*s_i², and
```
1/4 - 2w + 3v² - P = 0.
```
In an even-seed specialization, f is the exceptional quadratic, s_f in 4 Z_2, alpha_f in 1+4 Z_2, and alpha_g,alpha_h have valuation -k<0. All constants f_i(0) are odd 2-adic units, with
```
alpha_i*f_i(0) = w+(v+1/2)*s_i.
```

If s_g,s_h are both integral at 2, the weighted slope equation gives v2(s_g-s_h)>=k+2. Accordingly S is even, v has valuation at least -1, and the equation for f(0) shows w is an odd unit (v+1/2 times s_f is even). If s_g is even, (v+1/2)*s_g is integral. If s_g is odd, then S=2 mod 4 because s_f=0 mod 4 and s_g=s_h mod 4; now v+1/2=(S+2)/4 itself is integral. Either way the equation for g(0) is impossible, since its left side has valuation -k.

Otherwise both s_g,s_h have the same valuation -r<0, with v2(S)=1-r and v2(P)=-2r. Put L=1-alpha_f, which is divisible by 4. The weighted slope equation gives
```
w = -L*s_g*s_h + alpha_f*s_f*(s_f-s_g-s_h).
```
The first term has valuation at least 2-2r, and the second at least 3-r. Thus v2(w)>=2-2r. But v2(3v²)=-2-2r is strictly below the valuations of 1/4, 2w and P, contradicting the necessary equation above. This rules out u=0 for every even seed; it is not a finite-height argument.

## Projective reduction to two rational perfect-power conditions

By reflecting x, assume S>0. Write the slopes as k*n_i for primitive ordered nonzero integers n_1<n_2<n_3, with both signs present and k>0 rational. Here n is primitive in the sense gcd(n_1,n_2,n_3)=1. Write N=sum n_i>0, P_n=sum pairwise products, T_n=product n_i. Let u=a/b reduced, b>0, u not 1 or 1/2. The positivity condition w=(1-u)sum alpha_i*s_i² requires (b-a)(2a-b)T_n>0. The remaining equations fix v=k*(1-3u)*N/4, w=k²*2(2u-1)*T_n/N, and fix k² by
```
X = -[32(a-2b)(2a-b)T_n + 3(b-3a)² N³
      + 8a(b-3a)N² + 16N(-a²+3ab-b²)P_n],
k² = 4b²N/X.
```
Thus X>0 and X*N=Z² for some positive integer Z. For an integer implementation use the hat scale hats_i=(4bN)*n_i, hatv=(b-3a)*N², hatw=32bN(2a-b)T_n, hatA=Z². All are integers, and the actual scale is 1/(2Z). Compute the H_i of the [rational reduction](four-prime-asymmetric-rational-reduction.md) on the hats instead of the actual variables to obtain integral hatH_i. The scale of H_i is the sixth power of the scale of slopes. In particular with J=sum_{i<j}(hatH_i*hatH_j) the required value is
```
d^4 = product(hatH_i)*(2Z)^6 / J².
```
Before testing whether this is a fourth power, require each hatH_i>0 and product(hatH_i) to be a square. These are exact necessary tests, not heuristic near-integer tests.

## Bounded experiment, not a general exclusion

Enumerated |n_i|<=60, |a|<=50, b<=50, including u=0 as an independent check. After the sign test there were 206,101,637 tuples. Of these 46,856 passed the positive rational scale test and 5,997 had all three positive hatH_i. Only one passed the square-class test: n=(-7,7,22), u=0, Z=660. Its d^4 is exactly 5625/13456=(75/116)², not even a rational fourth power, and in particular not an integer. All H_i computations and fourth-power arithmetic used exact integers. In the bounded scale test the integer X*N is below 2^53; checked the candidate root by integer squaring.

There is no claim about heights outside these bounds. The u=0 argument above, unlike the experiment, applies at arbitrary height. The remaining nonzero interpolation parameters and the unrestricted conjecture remain open.
