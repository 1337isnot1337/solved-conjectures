# Triangle counts, class maxima and numerical scores

Write $`\mathbb N=\{0,1,2,\ldots\}`$ and $`I_d=\{i\in\mathbb N:i<d\}`$. For each $`d\in\mathbb N`$, **Site** in dimension $`d`$ is the real Euclidean space $`\mathbb R^{I_d}`$ with its usual Euclidean distance $`\mathop{\mathrm{dist}}`$.

## Counting triangles

Fix any $`d\in\mathbb N`$, finite set $`S`$ of sites in dimension $`d`$, set of real scales $`L\subseteq\mathbb R`$, and real numbers $`a,b,c`$. The natural number **triangleCount** $`C(S,L,a,b,c)`$ counts the three-element subsets $`T\subseteq S`$ satisfying both of the following conditions.

**1.** The points of $`T`$ are noncollinear over $`\mathbb R`$.

**2.** There exist $`x,y,z\in T`$ with $`x\ne y`$, $`x\ne z`$, $`y\ne z`$, and a single $`t\in L`$ for which
```math
   \mathop{\mathrm{dist}}(x,y)=ta,\qquad
   \mathop{\mathrm{dist}}(y,z)=tb,\qquad
   \mathop{\mathrm{dist}}(z,x)=tc.
```

Each qualifying subset counts once, regardless of the number of witnessing orders or scales. Different subsets may use different witnesses. The count itself imposes no further restrictions on the parameters or scales.

## Attainable counts and the maximum

For every $`d,n\in\mathbb N`$, $`L\subseteq\mathbb R`$ and $`a,b,c\in\mathbb R`$, **classCounts** is the set $`A_{d,n,L}(a,b,c)`$ of all integers $`v`$ such that
```math
0\lt a\le b\le c\lt a+b
```
and there exists a finite set $`S\subseteq\mathbb R^{I_d}`$ with $`|S|=n`$ and $`C(S,L,a,b,c)=v`$, viewing the count as an integer. If the displayed inequalities fail, the set is empty.

Given $`d,n,L`$ as above, an integer $`v`$ and any proposition $`P`$, **IsClassMaximum** holds precisely when both statements hold.

**1.** There exist real $`a,b,c`$ with $`v\in A_{d,n,L}(a,b,c)`$.

**2.** For every real $`a,b,c`$ and every $`w\in A_{d,n,L}(a,b,c)`$,
```math
   w\le v\quad\text{and}\quad
   \bigl(w=v\ \Longrightarrow\ (a=c\ \Longleftrightarrow\ P)\bigr).
```

Thus the maximum must be attained. If $`P`$ is true, every attaining triple is equilateral since $`a\le b\le c`$. If $`P`$ is false, every attaining triple has $`a<c`$. No such condition applies at smaller counts.

## Scores of indexed parts

For all $`m\in\mathbb N`$, define **orthogonalPairs** and **internalEquilaterals**, respectively, by
```math
O(m)=
\begin{cases}
m & 4\mid m,
\\ m-1 & 4\nmid m,
\end{cases}
\qquad
E(m)=4\left\lfloor\frac{m}{12}\right\rfloor+
\max\{(m\bmod 12)-8,0\}.
```
The remainder lies between $`0`$ and $`11`$. Natural-number subtraction truncates at zero, and $`4\mid 0`$.

For any $`r,n\in\mathbb N`$ and any function $`u:I_r\to\mathbb N`$, write $`u_i=u(i)`$. The natural numbers **rigidScore** and **regularScore** are
```math
R_n(u)=
\sum_{\substack{T\subseteq I_r\\ |T|=3}}\ \prod_{i\in T}u_i
+\sum_{i\in I_r} O(u_i)\max\{n-u_i,0\},
\qquad
Q_n(u)=R_n(u)+\sum_{i\in I_r}E(u_i).
```
The first sum uses unordered triples of distinct indices, each once. Empty sums are zero. Neither score requires the entries to sum to $`n`$.

For every $`r,n\in\mathbb N`$ and every function $`f:(I_r\to\mathbb N)\to\mathbb N`$, **partitionScores** is the set of all integers $`v`$ for which there exists $`u:I_r\to\mathbb N`$ with
```math
\sum_{i\in I_r}u_i=n\quad\text{and}\quad f(u)=v,
```
where the value of $`f`$ is viewed as an integer. Parts are indexed, may be zero and need not be sorted. Equal score values occur only once in this set.

## Exceptional score

For every $`k,j\in\mathbb N`$ and every $`\sigma\in\mathbb Z`$, put $`m=4k`$ and $`h=\sigma j`$ in $`\mathbb Z`$. The integer **exceptionalScore** is
```math
m^3+(6+h)m^2+4hm+
\begin{cases}
4-2\sigma & j=3,
\\ 0 & j\ne 3
\end{cases}
-16\,p(k).
```
Here $`p(k)`$ is the least prime divisor of $`k`$ for $`k\ge2`$, with $`p(0)=2`$ and $`p(1)=1`$. All terms in this formula use integer arithmetic, including both subtractions.
