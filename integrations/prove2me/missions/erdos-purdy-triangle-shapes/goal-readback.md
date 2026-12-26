# Eventual maxima for triangle classes in even dimensions

For every natural number $`r\ge 3`$, there exists a natural number $`N_r`$ such that for every natural number $`n\ge N_r`$ there exist three integers $`C,A,S`$ satisfying all the assertions below simultaneously. The threshold may depend on $`r`$. Throughout, $`\mathbb N`$ includes zero, and a maximum is a value attained by some choice of the indicated arguments and at least as large as the value for every such choice.

## Two numerical maxima

Let $`I_r=\{0,\ldots,r-1\}`$. Allow every indexed tuple $`u=(u_i)_{i\in I_r}`$ of nonnegative integers with $`\sum_{i\in I_r}u_i=n`$, including tuples with zero parts. For $`q\in\mathbb N`$, put
```math
O(q)=
\begin{cases}
q & 4\mid q,
\\ q-1 & 4\nmid q,
\end{cases}
\qquad
E(q)=4\left\lfloor q/12\right\rfloor+\max\{(q\bmod 12)-8,0\},
```
where $`q\bmod 12`$ is the remainder in $`\{0,\ldots,11\}`$. Define
```math
R_n(u)=\sum_{\substack{i,j,\ell\in I_r\\ i\lt j<\ell}}u_i u_j u_\ell
       +\sum_{i\in I_r}O(u_i)(n-u_i).
```
Every $`u_i\le n`$ on this domain. The first sum counts each three-element index set once. Then
```math
C=\max_u R_n(u),\qquad
A=\max_u\left(R_n(u)+\sum_{i\in I_r}E(u_i)\right).
```
Each maximum ranges over all the tuples just specified, independently of the other.

## Three geometric maxima

Let $`X`$ range over all sets of exactly $`n`$ points in real Euclidean space $`\mathbb R^{2r}`$. Let $`(a,b,c)`$ range over all real triples satisfying $`0<a\le b\le c<a+b`$. For a set $`L`$ of allowed real scales, let $`F_L(X;a,b,c)`$ be the number of unordered three-element subsets of $`X`$ that are noncollinear and admit a listing by pairwise distinct points $`x,y,z`$ and a common scale $`t\in L`$ with
```math
\|x-y\|=ta,\qquad \|y-z\|=tb,\qquad \|z-x\|=tc.
```
The triple $`(a,b,c)`$ is fixed for the entire count. The listing and scale may vary from subset to subset. A subset is counted only once, however many witnesses it admits. All counts and scores are viewed as integers.

**1.** **Congruent triangles.** $`C=\max_{X,a,b,c}F_{\{1\}}(X;a,b,c)`$. For every permitted $`X,a,b,c`$ achieving $`C`$ at this fixed scale, $`a=c`$, so $`a=b=c`$.

**2.** **Equilateral triangles of all sizes.** $`A=\max_X F_{(0,\infty)}(X;1,1,1)`$.

**3.** **Similar triangles.** $`S=\max_{X,a,b,c}F_{(0,\infty)}(X;a,b,c)`$. For every permitted $`X,a,b,c`$ achieving $`S`$ with positive scales,
```math
   a=c\quad\Longleftrightarrow\quad S=A.
```
Thus when $`S=A`$, every maximizing triple is equilateral. When $`S\ne A`$, every maximizing triple is nonequilateral.

The point sets witnessing the three maxima may be chosen independently.

## Dependence on dimension

If $`r\ge4`$, then $`S=A`$.

If $`r=3`$, take **every** $`k,j\in\mathbb N`$ and $`\sigma\in\mathbb Z`$ satisfying
```math
j\le6,\qquad \sigma\in\{1,-1\},\qquad n=12k+\sigma j
```
with the last equality in the integers. All conclusions below apply for each such representation, including both signs when $`j=0`$ and both representations at a midpoint $`j=6`$.

Let $`W`$ mean that $`1\le j\le3`$, $`k>1`$, and $`k`$ is not prime. Then $`A<S`$ if and only if $`W`$ holds.

If $`W`$ holds, let $`p(k)`$ be the least prime divisor of $`k`$, put $`m=4k`$ and $`h=\sigma j`$, and use integer arithmetic to obtain
```math
  S=m^3+(6+h)m^2+4hm+
  \begin{cases}
  4-2\sigma & j=3,
  \\ 0 & j\ne3
  \end{cases}
  -16p(k).
```

If $`W`$ fails, then $`S=A`$.
