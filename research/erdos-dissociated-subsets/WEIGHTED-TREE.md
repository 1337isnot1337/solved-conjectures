# Weighted binary trees for the exact dissociation bound

[Issue 1101](https://github.com/1337isnot1337/solved-conjectures/issues/1101) · [Source screen](screening.md) · [Large sets](dense.md) · [Exact arithmetic](weighted_tree.py)

**Partial theorem, 12 December 2026.** Suppose $`P`$ is a nonempty finite set of positive reals, and write $`d(P)`$ for the largest number of elements with pairwise distinct subset sums. If $`\max P\le(3/2)\min P`$ then

```math
 |P|\le 2^{d(P)}-1 .
\tag{1}
```

More generally suppose $`q`$ is a positive integer such that in every relation

```math
 \sum_{p\in P}\varepsilon_p p=0,\qquad \varepsilon_p\in\{-1,0,1\},
```

the coefficient sum is zero or has absolute value at least $`q`$. Then (1) holds for

```math
 \frac{\max P}{\min P}\le 1+\frac q2 .
\tag{2}
```

In particular, for **odd integers** the conclusion holds at ratio two, and in fact at ratio $`21/10`$. For large $`q`$ another sufficient ratio is $`1+q/(1+16/q)`$. A set in a single invertible residue class modulo $`q`$ satisfies the coefficient-sum hypothesis.

This addresses the positive-set form of [Erdős 963(ii)](https://www.erdosproblems.com/963), from [Erdős, 1965, p. 188](https://old.renyi.hu/~p_erdos/1965-02.pdf#page=8). Indeed for any real set $`A`$, its distinct nonzero absolute values form a set $`P`$ with the same dissociation dimension and $`|A|\le2|P|+1`$. Negating individual elements preserves the absence of nontrivial ternary relations. Conversely taking zero and both signs of every member of $`P`$ shows that the all-size floor conjecture is equivalent to (1) without any ratio hypothesis.

The proof builds on [Plasma AI, L212](https://github.com/plasma-ai/erdos/blob/bdb2d5d5baaee57fc2dfe588810e501d6063c745/wiki/theory/number_theory/L212_bounded_ratio_dissociated_subset/_proof.md), which gives the positive bound at ratio $`4/3`$ and more generally yields it at $`1+q/3`$. We keep the cost of a pivot proportional to its **own** value, discounting points farther up the interval when counting close companions. We also deduct the contribution of pivots that cannot furnish the required number of distinct levels. This improves the bound for every size, independently of the [asymptotic theorem](dense.md). The unrestricted claim is open here.

## A pivot and its costs

It suffices to consider $`|P|=N=2^k`$ and to find $`k+1`$ dissociated elements. One may take any such subset of the given set for $`k=\lfloor\log_2|P|\rfloor`$. Assume $`k\ge1`$ since a single positive element is dissociated. Set

```math
 A=\min P,\qquad L=\max P-A,\qquad x_p=(p-A)/L .
```

Assign distinct integer labels $`z_p`$ to the elements, preserving zero relations. For example, in a rational basis of their span clear denominators and take an integral linear functional outside the finitely many hyperplanes identifying two labels. The costs will still use the original real numbers.

At pivot $`p`$, the level of $`u\ne p`$ is the exponent of two in $`z_u-z_p`$. Let $`m_p(r)`$ count the different levels represented by points with $`|x_u-x_p|\le r`$. Call the pivot eligible if $`m_p(1)\ge k`$. For any nonempty subset of points, the sum over its pivots of $`2^{-m}`$, where $`m`$ counts all levels in that subset, is one. This is the binary tree identity of L212. Split the labels at the first binary digit, from the low end, on which they differ. Each pivot has one level from the other part in addition to its levels inside its part. This proves the identity by induction from the singleton.

For an eligible pivot choose one cheapest representative of each level and take the $`k`$ cheapest such representatives. Their total normalized cost is

```math
 F_p=\int_0^1 D_p(r)\,dr,\qquad D_p(r)=(k-m_p(r))_+ .
```

Indeed the integrand counts how many of these $`k`$ costs exceed $`r`$. If $`F_p\lt q p/L`$, the representatives together with the pivot are dissociated. In a ternary zero relation on them, a nonzero coefficient sum $`s`$ would force

```math
 q p\le |s p|
 =\left|\sum_{u\ne p}\varepsilon_u(u-p)\right|\le L F_p .
```

For $`s=0`$ the same relation on integer labels gives a signed sum of the differences $`z_u-z_p`$ equal to zero. The least level used cannot cancel, so every coefficient away from the pivot is zero, and the remaining one also vanishes.

## Counting only eligible pivots

Let $`b`$ be the fraction of ineligible points. Each has $`2^{k-m_p(1)}\ge2`$, so the tree identity gives $`b\le1/2`$. Write $`\mathbb E_*`$ for the uniform average over eligible points. For $`n\ge2`$ and

```math
 1/n\le r\lt 1/(n-1)
```

partition $`[0,1]`$ into $`n`$ equal cells, numbered $`0,\ldots,n-1`$ from the left, assigning endpoints on the right to the next cell except for $`1`$. Within each occupied cell every level from that cell contributes to $`m_p(r)`$. Hence the sum in any cell of $`2^{k-m_p(r)}`$ is at most $`N`$.

Take any nondecreasing sequence of nonnegative integers $`a_0,\ldots,a_{n-1}`$ and set $`w_j=2^{-a_j}`$. Use $`j(p)`$ for the cell of $`x_p`$. The ineligible points contribute at least $`2bNw_{n-1}`$ to the weighted sum, so

```math
\begin{aligned}
 \mathbb E_*\,2^{k-m_p(r)-a_{j(p)}}
 &\le \frac{\sum_j w_j-2b w_{n-1}}{1-b}
 \\ &\le 2\sum_{j=0}^{n-2}w_j=:T_n .
\end{aligned}
\tag{3}
```

The fraction is nondecreasing in $`b`$ since the sum of all weights is at least twice their minimum.

For any integer $`s\ge1`$, integer $`u`$ and nonnegative integer $`a`$,

```math
 u_+\le a+s-1+2^{u-a-s}.
```

For positive $`u`$ this follows from $`2^v\ge v+1`$ for integer $`v=u-a-s`$, while the other case is immediate. Applying this to (3) gives

```math
 \mathbb E_* D_p(r)\le\mathbb E_* a_{j(p)}+\psi(T_n),
 \qquad \psi(T)=\min_{s\ge1,\ s\in\mathbb Z}\left(s-1+2^{-s}T\right).
\tag{4}
```

For $`T\ge2`$ a minimizer is $`s=\lfloor\log_2 T\rfloor`$, by comparing consecutive terms. In particular $`\psi`$ is increasing and $`\psi(2^s)=s`$ for positive integers $`s`$.

## Weights depending on the scale

Fix a positive integer $`h`$. Use zero charges $`a_j`$ for $`n\le h`$ and otherwise set

```math
 a_j=\lfloor qh j/n\rfloor .
```

In the latter case $`a_{j(p)}\le qh x_p`$. Such charges occur only for $`r\lt1/h`$, so their total integral is at most $`q x_p`$. Integration of (4) gives

```math
 \mathbb E_* (F_p-q x_p)\le
 B(q,h):=\sum_{n=2}^\infty\frac{\psi(T_n)}{n(n-1)} .
\tag{5}
```

Consequently $`B(q,h)\lt q A/L`$ suffices for (1), by taking an eligible pivot no worse than the average. The quantity $`B(q,h)`$ is nonincreasing in $`q`$ at fixed $`h`$.

**Small parameters.** For $`2^{j+5}\lt n\le2^{j+6}`$ we have $`T_n\le2n\le2^{j+7}`$. Hence the tail after $`n=32`$ is at most $`\sum_{j\ge0}(j+7)/2^{j+6}=1/4`$. With this tail bound the [exact rational sums](weighted_tree.py) give

```math
\begin{aligned}
 B(1,4)&\le \frac{18102152886782903}{9241827385190400}\lt2,
 \\ B(2,3)&\le \frac{3670752990801707}{2053739418931200}\lt\frac{20}{11}.
\end{aligned}
```

The first inequality proves (2) for every $`q`$. The second proves the stated improvement for $`q=2`$.

**Large coefficient gaps.** Take $`h=1`$. We have

```math
 T_n\le 2+\frac4{2^{q/n}-1}
```

by bounding the terms after the first by a geometric progression. For $`n\le q`$ take $`s=1`$ in (4), so $`\psi(T_n)-1\le 4\cdot 2^{-q/n}`$. In the corresponding interval of $`r`$ we have $`1/n\ge r/2`$, and the integral of this upper bound is at most $`8/(q\log_e2)`$. For $`n\gt q`$,

```math
 T_n\le 2+\frac{4n}{q\log_e2}\lt 8n/q .
```

In the block $`2^j q\lt n\le2^{j+1}q`$ the excess $`\psi(T_n)-1`$ is thus at most $`j+3`$. The sum of these contributions is at most $`\sum_{j\ge0}(j+3)/(2^{j+1}q)=4/q`$. Together these estimates give $`B(q,1)\lt1+16/q`$, as required.

## Limits

The odd-set consequence still has the right side $`2^{d(P)}-1`$. A direct summation over valuation classes would need the stronger $`2^{d(P)-1}`$ for every odd set. The argument also leaves positive sets of ratio two without a coefficient restriction untreated. This is a written partial result without independent review or Lean verification.
