# The eventual maximum in three-dimensional Euclidean space

Let $`\mathbb N=\{0,1,2,\ldots\}`$. In $`\mathbb R^3`$ use coordinates indexed by $`0,1,2`$ and the usual Euclidean distance. For a finite point set $`S`$, let $`T(S)`$ count the unordered three-element subsets $`A\subseteq S`$ that are noncollinear and admit a labeling by distinct points $`x,y,z`$ with $`\|x-y\|_2=\|x-z\|_2`$. Each such subset counts once, including an equilateral triangle. Collinear triples never count.

For any $`c,m\in\mathbb N`$, define
```math
\begin{aligned}
 C(c)&=c\left\lfloor\frac{c-1}{2}\right\rfloor-
 \begin{cases}
   \left\lfloor\frac{2c}{3}\right\rfloor & c\equiv3\pmod 6,
   \\ 0 & \text{otherwise},
 \end{cases}
 \\ F(c,m)&=m\binom c2+c\left(m+\left\lfloor\frac m2\right\rfloor\right)+C(c).
\end{aligned}
```
The arithmetic is in $`\mathbb Z`$, with $`\binom c2=0`$ for $`c<2`$ and $`\lfloor(c-1)/2\rfloor=-1`$ for $`c=0`$.

There exists $`N\in\mathbb N`$ such that for every $`n\in\mathbb N`$ with $`n\ge N`$, there exist $`c,m\in\mathbb N`$ with $`c+m=n`$ satisfying all three conditions below.

1. For every $`a,b\in\mathbb N`$ with $`a+b=n`$, one has $`F(a,b)\le F(c,m)`$.
2. For every finite $`S\subseteq\mathbb R^3`$ with $`|S|=n`$, one has $`T(S)\le F(c,m)`$.
3. There exists a finite $`S\subseteq\mathbb R^3`$ with $`|S|=n`$ and $`T(S)=F(c,m)`$.

The pairs are ordered and either entry may be zero. The maximizing pair may depend on $`n`$ and need not be unique. The attaining set has no prescribed decomposition into parts of sizes $`c`$ and $`m`$. The assertion imposes no condition for $`n<N`$.
