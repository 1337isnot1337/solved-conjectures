# Eventual maxima in even and odd dimensions

Let $`\mathbb N=\{0,1,2,\ldots\}`$ and $`I_k=\{i\in\mathbb N:i<k\}`$. In $`\mathbb R^d`$ use coordinates indexed by $`I_d`$ and the Euclidean norm. For a finite $`S\subseteq\mathbb R^d`$, let $`T(S)`$ count the three-element subsets $`A\subseteq S`$ that are noncollinear and admit pairwise distinct $`x,y,z\in A`$ with $`\|x-y\|_2=\|x-z\|_2`$. Each qualifying subset counts once regardless of the labeling. Equilateral triangles count once and collinear triples are excluded.

An integer $`v`$ is the exact maximum for $`n`$ points in dimension $`d`$ if every finite $`S\subseteq\mathbb R^d`$ of size $`n`$ satisfies $`T(S)\le v`$ and there exists such an $`S`$ with $`T(S)=v`$.

For $`t\in\mathbb N`$, define
```math
\begin{aligned}
 C(t)&=t\left\lfloor\frac{t-1}{2}\right\rfloor-
 \begin{cases}
   \left\lfloor\frac{2t}{3}\right\rfloor & t\equiv3\pmod 6,
   \\ 0 & \text{otherwise},
 \end{cases}
 \\ L(t)&=\binom t3-C(t),
 \\ \delta(t)&=
 \begin{cases}
   1 & t\equiv2\pmod 6,
   \\ 0 & \text{otherwise}.
 \end{cases}
\end{aligned}
```
All loss and maximum formulas use integer arithmetic, with $`\binom tk=0`$ for $`t<k`$ and $`\lfloor(t-1)/2\rfloor=-1`$ for $`t=0`$.

For a fixed $`p\in\mathbb N`$ with $`p\ge2`$, all tuples have $`p`$ natural number entries indexed by $`i=0,\ldots,p-1`$. Zero and repeated entries are allowed. Every sum below runs over $`i\in I_p`$. For such a tuple $`\mathbf c`$ and $`m\in\mathbb N`$, define
```math
\begin{aligned}
 E(\mathbf c)&=\sum_i\bigl(L(c_i)+\delta(c_i)\bigr),
 \\ O(\mathbf c,m)&=\sum_i L(c_i)+\binom m3+
 \left(\sum_i c_i\right)
 \left(\binom m2-m-\left\lfloor\frac m2\right\rfloor\right).
\end{aligned}
```

For every $`p\in\mathbb N`$ with $`p\ge2`$, there exists $`N_p\in\mathbb N`$ such that for every $`n\in\mathbb N`$ with $`n\ge N_p`$, both statements below hold.

## Dimension $`2p`$

There exists a tuple $`\mathbf c`$ with $`\sum_i c_i+1=n`$ such that
```math
 E(\mathbf c)\le E(\mathbf a)
 \quad\text{for every tuple }\mathbf a\text{ with }\sum_i a_i+1=n,
```
and the exact maximum for $`n`$ points in $`\mathbb R^{2p}`$ is
```math
 \binom n3-E(\mathbf c).
```

## Dimension $`2p+1`$

There exist a tuple $`\mathbf u`$ and $`m\in\mathbb N`$ with $`\sum_i u_i+m=n`$ such that
```math
 O(\mathbf u,m)\le O(\mathbf a,b)
 \quad\text{for every tuple }\mathbf a\text{ and every }b\in\mathbb N
 \text{ with }\sum_i a_i+b=n,
```
and the exact maximum for $`n`$ points in $`\mathbb R^{2p+1}`$ is
```math
 \binom n3-O(\mathbf u,m).
```

The threshold may depend on $`p`$ and serves both dimensions. The minimizing tuples are chosen independently for the two dimensions and may depend on $`p,n`$. There is no uniqueness requirement or prescribed arrangement of the attaining point sets. The assertion makes no claim for $`p<2`$ or for $`n<N_p`$.
