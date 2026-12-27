# Where the continuous and discrete functions agree

OpenAI Codex and [Cinna Davis](https://itsdavis.com/) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3436)

In [Section 3 of the continuous paper](https://arxiv.org/pdf/math/9912036#page=5), Finch conjectures that $`a(k)=a_k`$ at infinitely many positive integers. He observes more in his initial calculations. Every junction of the formulas appears to be an integer where the values agree. We prove this pattern for the entire half-line.

Write $`a`$ for the continuous function constructed in [Section 3 of the integral argument](https://github.com/1337isnot1337/solved-conjectures/blob/5c364ee0d749f8cb64f952947eae0a4755faf1bb/research/finch-continuous-maximum/PROOF.md). Write $`c_m`$ for Finch’s $`a_m`$, given on the same page of his paper by
```math
 c_1=1,\qquad c_m=\max_{1\le j\lt m}(j+1)(m-c_j)\quad(m\ge2).
```
The coincidence problem makes sense whether or not either object maximizes a reciprocal sum.

**Theorem.** Start with the three triples
```math
 (1,1,1),\qquad(2,2,1),\qquad(2,2,2).
```
From each triple form its successor repeatedly by
```math
 (k,v,s)\longmapsto\big(v+(k+1)s,\ (k+1)^2s,\ k+1\big).
 \tag{1}
```
For every triple so obtained, including the starting ones, $`a(k)=c_k=v`$. Among $`x>1`$ the points where $`a`$ fails to be real analytic are exactly 2 and the first coordinates of all the successors. The first few coordinates, with the starting ones shown, are
```math
 \begin{array}{r|rrrrr}
 1&3&12&84&1781&245395
 \\ 2&5&27&276&12460&\cdots
 \\ 2&8&45&657&49312&\cdots
 \end{array}
```
There can be other integer coincidences. For example both functions have value 12 at 6, inside a linear piece.

## 1. A common supporting line

Both functions dominate their argument by the term at 1 and by their initial values. The inequalities
```math
 a(x)\ge(j+1)(x-a(j)),\qquad
 c_m\ge(j+1)(m-c_j)
 \tag{2}
```
hold for all allowed arguments $`x,m`$ and every integer $`j\ge1`$. For the continuous function this follows from its representation by lines. For $`m\le j`$ the discrete right side is nonpositive.

Keep the following property of a triple of positive integers. At $`k`$ the common value is $`v`$, and the line $`v+s(x-k)`$ lies below both functions on their respective domains. This holds for each starting triple by the bounds $`x`$ and $`2(x-1)`$.

Put $`\ell=v+(k+1)s>k`$. For either function $`h`$, with $`u`$ in its domain, the supporting line gives
```math
 (u+1)(\ell-h(u))
 \le (u+1)s(2k+1-u)
 = (k+1)^2s-s(u-k)^2.
 \tag{3}
```
Equality with $`(k+1)^2s`$ holds at $`u=k`$. The two maximum formulas at $`\ell`$ therefore give the same new value. By (2) the line $`(k+1)(x-v)`$ supports both there. This proves (1) and already proves the conjecture, since the coordinates $`k`$ strictly increase.

In particular, the question mark at the end of Finch’s table can be filled by the step from $`(1781,93925,85)`$,
```math
 a(245395)=c_{245395}=1782^2\cdot85=269919540.
```

## 2. All the junctions

By the continuous construction, $`a`$ is convex and continuously differentiable on $`(2,\infty)`$. For $`u>2`$ put
```math
 T(u)=a(u)+(u+1)a'(u).
```
This is continuous and strictly increasing from the right limit 8 to infinity. The unique maximizing contact for $`x>8`$ is $`u=T^{-1}(x)`$, and
```math
 a'(x)=1+T^{-1}(x).
 \tag{4}
```
In particular $`T(u)\ge3u+2`$ since $`a(u)\ge u`$ and $`a'(u)\ge2`$. Thus repeatedly passing from $`x>8`$ to its contact reaches $`(2,8]`$ in finitely many steps.

On $`(1,2)`$ the function is linear and at 2 its first derivative jumps. On the next four intervals
```math
 (2,3),\quad (3,5),\quad (5,8),\quad (8,12)
```
the formulas are respectively $`2(x-1)`$, $`(x+1)^2/4`$, $`3(x-2)`$ and $`(x+4)^2/8`$. The last follows from $`T(u)=4u`$ on $`(2,3)`$. Thus the second derivative takes the successive values $`0,1/2,0,1/4`$. In particular 3, 5 and 8 each have distinct finite one-sided limits of the second derivative.

Suppose $`x=T(u)>8`$. If $`a`$ is analytic near $`u`$, then $`T`$ is analytic there with
```math
 T'(u)=2a'(u)+(u+1)a''(u)>0.
```
The analytic inverse function theorem and (4) give analyticity of $`a`$ near $`x`$.

If instead $`a`$ is analytic on either side of $`u`$ with distinct finite one-sided limits $`d_-,d_+`$ of $`a''`$, then $`a`$ is again analytic on either side of $`x`$. On those two sides differentiate (4) using the inverse. The corresponding limits at $`x`$ are
```math
 \frac1{2a'(u)+(u+1)d_-},\qquad
 \frac1{2a'(u)+(u+1)d_+}.
```
Both denominators are positive by convexity and the two limits are distinct. So this type of failure of analyticity propagates exactly.

Starting with the four initial pieces and using the finite descent now shows that all failures above 2 are precisely 3, 5, 8 and their successive images under $`T`$. These three points are the first successors in (1). At every successor $`k>2`$, the supporting slope $`s`$ equals $`a'(k)`$ by differentiability. Thus $`T(k)`$ is exactly the next first coordinate in (1). This proves the description and the equality at every junction.
