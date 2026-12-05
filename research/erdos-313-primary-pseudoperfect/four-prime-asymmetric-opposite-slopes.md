# No opposite slopes at an even seed; a smaller square-class certificate

Partial work for [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This concerns the asymmetric (1,2,2,2) polynomial branch. Use the notation of [the rational reduction](four-prime-asymmetric-rational-reduction.md) and [the 2-adic slope restriction](four-prime-asymmetric-zero-sum-obstruction.md).

## If all slopes are 2-adically integral, u cannot be

In an even-seed specialization, the exceptional f has s_f in 4 Z_2 and alpha_f in 1+4 Z_2, while alpha_g,alpha_h both have valuation -k<0. Set L_0=1-alpha_f. If the slopes are integral, the weighted mean equation gives v2(s_g-s_h)>=k+2, so S is even. It also gives the exact weighted second-moment identity
```
M = sum alpha_i*s_i² = -L_0*s_g*s_h + alpha_f*s_f*(s_f-s_g-s_h),
```
so M is divisible by 4. In the remaining branch u!=1, S!=0, we know v=(1-3u)*S/4 and w=(1-u)*M. If u were integral at 2 then v would have valuation at least -1 and w would be divisible by 4. The constant of f is
```
f(0) = [u*s_f²+(v+1/2)*s_f+w]/alpha_f.
```
Every summand in the bracket is even, a contradiction. Therefore u has negative valuation if all three slopes are integral.

## An opposite pair forces u integral: contradiction

Suppose the slopes are -a,a,c, with a,c nonzero and c distinct from both members of the pair. Here S=c and T=-a²*c. The interpolation and weighted moment equations give
```
M = 2(1-2u)*a²/(1-u),
alpha_c = (1-3u)*a² / [(1-u)*(c²-a²)].
```
The second formula also follows from M=a²+alpha_c*(c²-a²). When u has negative valuation the ratio (1-3u)/(1-u) is a 2-adic unit. We show this is inconsistent in both assignments of f.

* **f has slope c.** Write n=v2(c)>=2 and m=v2(a). The weighted mean gives v2(c)=v2(a)+1-k, because the difference of the weights on the opposite pair has valuation 1-k: their sum is divisible by 4 and each has valuation -k. Thus m=n+k-1 >=2. When k>1, v2(c²-a²)=2n, so a unit ratio would give v2(alpha_c)=2(k-1)>0. When k=1, m=n and v2(c²-a²)>=2n+3 since odd squares agree mod 8, giving v2(alpha_c)<=-3. Both violate v2(alpha_f)=0.
* **f has slope a**, allowing reflection to cover f=-a. Put n=v2(a)>=2. The weighted mean reads alpha_c*(c+a)=-(2alpha_f-1)*a, so v2(c+a)=n+k and v2(c)=n. If k>=2, v2(c-a)=n+1, giving v2(c²-a²)=2n+k+1. If k=1 the odd-square rule gives v2(c²-a²)>=2n+3. A unit ratio then gives v2(alpha_c)<-k in either case, though c is nonexceptional.

Thus all slopes would be integral at 2 and u would have to be integral as well, contrary to the first result. This excludes an opposite pair at **every even seed**, independently of heights or the numerical value of d.

## Square class without the three remainder computations

For the still-open asymmetric case put beta=2(2u-1)/(1-u) and choose either endpoint x=1/2 of D. Use
```
R = product_i(1+beta*s_i/S),   lambda = product_i(b_i+s_i/2),
Delta = product_{i<j}(s_i-s_j).
```
The weights are determined by their moments (1,0,M): applying them to (s-s_j)(s-s_k) yields alpha_i=(M+s_j*s_k)/[(s_i-s_j)(s_i-s_k)]. As M=beta*T/S, the product of the three numerators is T²*R, while the product of the denominators is -Delta². Thus the normalized constant is
```
C_required = -lambda*Delta²/(T²*R).
```
The signs are lambda>0 and R<0 for a positive template. The square-class test can now be made with the smaller product -lambda*R, which must be a rational square for an integer d. This is equivalent to the earlier square-class test, cheaper to compute once the weights and endpoint values are available; the fourth-power condition is still stronger.

The opposite-slope restriction rules out, at arbitrary height for even seeds, the shape of the sole square-class survivor in [the last bounded scan](four-prime-asymmetric-projective-test.md). No general rational obstruction or solution is claimed.
