# A denominator-free 2-adic test for all three-quadratic templates

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This concerns the (1,2,2,2) polynomial branch, including the remaining asymmetric slopes. It does not classify arbitrary extensions.

Let p=t+d, with d a positive odd integer, and let q_i(t) be three rational quadratics satisfying the exact identity
```
d product_i(q_i) - t(t+d) sum_{i<j}(q_i q_j) = 1.
```
Suppose the q_i(t0) are odd integers at an even integer t0. This covers the necessary specialization for a coprime four-prime extension of an even seed. Set y=t/d, D=y(y+1), f_i(y)=q_i(d*y)/d and C=d^(-4). Then
```
product_i(f_i) - D sum_{i<j}(f_i f_j) = C.
```
In particular C is 1 modulo 16.

## No hidden denominator at 2

First translate to y0=t0/d, which is 2-adically even, so that the constants of the translated f_i are units. Let m_i be the least 2-adic valuation of a coefficient of the translated f_i; then m_i<=0. Replace f_i by 2^(m_i) F_i with F_i primitive at 2, and divide the identity by 2^(sum m_i). If some m_i is negative, the right side is even. Reducing modulo 2, the term omitting i from the pairwise product survives only for m_i=0. Cancel the product of the nonzero reductions of the F_i with m_i<0. Evaluating at the translated origin now gives 1=0: the surviving full product of the good F_i has constant 1 and D is zero there modulo 2. Thus all m_i=0. Translation back preserves integrality and the constants are still odd.

This argument also holds at an odd prime l if d is an l-adic unit, l divides t0(t0+d), and all specialized q_i(t0) are l-adic units. It does not require l-adic integrality beforehand.

## Shape modulo 2, 4 and 16

At y=0 and 1, D vanishes and the product is odd. Each quadratic reduction is therefore 1 or 1+D. Substituting the four possible counts of 1+D in the identity leaves only count one. Rename the unique one f; the other two are g,h, both 1 modulo 2.

Write f=D-1+2A and h=-g+2B. Since g is 1 modulo 2, g² is 1 modulo 4. The identity is
```
C = (f-D)gh-D f(g+h).
```
Modulo 4 this implies A+(1+D+D²)B=0 modulo 2. Since deg A,deg B<=2 and the multiplier has degree 4, both are even. Thus
```
f = D-1+4A,  h = -g+4B,  g = 1+2G
```
after renaming A,B. Substituting again, dividing the constant-subtracted equation by 4, and using C=1 mod 16 gives, modulo 4,
```
A + (1-D+D²+2G) B = G+G².
```
Here 1-D+D² = 1-y+2y³+y⁴. The coefficients of degrees 6 and 5 give B_2=B_1=0 modulo 4. The degree 4 and degree 3 coefficients then give
```
B_0 = G_2² (mod 4),  2 B_0 = 2 G_1 G_2 (mod 4).
```
Consequently if the y² coefficient of g is 2 modulo 4 then its y coefficient must also be 2 modulo 4. The same holds for h. Moreover all nonconstant coefficients of g+h are divisible by 16. In the exact identity the y^6 comparison strengthens the cancellation of the leading coefficients: if g,h have leading coefficients b,c and f has unit leading coefficient a, then b+c=bc(1-1/a), with a=1 mod 4. Hence v2(b)=v2(c)=k>=1 and v2(b+c)>=2k+2.

## Exact lift experiment and gap

For C=1, tested the labeled branch with f=1+D, g=h=1 modulo 2 by complete lifting through modulus 256. At precision M=2^j, a lift of a given triple by adding M(F,G,H) to its coefficients exists iff the identity residual divided by M lies in the image of
```
(F,G,H) -> F + (1+y+y^4)(G+H)
```
over F_2. In degrees 4,5,6 the residual determines G+H, and the degree 3 coefficient is then the sole compatibility check; degrees 0,1,2 determine F. Each compatible state has exactly eight lifts. State counts for 2,4,8,16,32,64,128,256 were 1,8,64,384,2048,10240,49152,229376. At mod 16 the rejected states from mod 8 were precisely those with G_2 odd and G_1 even, in agreement with the proof. These counts are for C=1 specifically, not a union over d. Surviving congruences are not exact rational templates. The all-asymmetric case and the full conjecture remain open.
