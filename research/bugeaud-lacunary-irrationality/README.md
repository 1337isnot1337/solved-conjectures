# The irrationality exponent of an arbitrary lacunary binary sum

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3209)

Let $`n_1\lt n_2\lt\cdots`$ be positive integers with $`\liminf_j n_{j+1}/n_j>1`$, and put

```math
 \xi=\sum_{j\ge1} 2^{-n_j}.
```

These are the hypotheses of [Bugeaud, Problem 10.40](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238), with lacunarity as in [Definition 2.15](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=47). The binary expansion has infinitely many ones separated by gaps tending to infinity, so $`\xi`$ is irrational. Its irrationality exponent $`\mu(\xi)`$ is the supremum of the real $`t`$ for which $`|\xi-p/q|\lt q^{-t}`$ has infinitely many solutions in relatively prime integers $`p,q`$ with $`q>0`$.

We give a formula using just the positions of the ones. At scale $`m`$ one reads a window of these positions, forms shifted copies with small integer weights, cancels nearby terms and measures the first surviving position past $`m`$. The essential point is that every exponent strictly between two and $`\mu(\xi)`$ is detected by such a calculation with **bounded** complexity along a sequence of scales. The formula uses neither continued fractions of $`\xi`$ nor a search through general rational approximants.

## 1. The formula

Here are the finite operations for integers $`m\ge1`$ and $`H\ge8`$. Write

```math
 W=W(m,H)=\{n_j:m/H\lt n_j\le Hm\}.
```

**Step 1.** Form the set of shifts $`s`$ in $`[0,m-m/H]`$ expressible as a sum of at most $`H`$ elements of $`W`$, with arbitrary signs and repetitions. The empty sum is allowed.

**Step 2.** Choose $`1\le r\le H`$ such shifts $`0=s_1\lt\cdots\lt s_r`$ and nonzero integer coefficients $`|c_i|\le H`$. Require

```math
   \left|\sum_{s_i\le H}c_i2^{H-s_i}\right|\ge 2^{H-1}.
```

This is just a check that the leading part does not cancel. The single shift zero with coefficient one always qualifies.

**Step 3.** List the pairs $`(s_i+n,c_i)`$ for $`n\in W`$, retaining multiplicities. Sort by position and split at each gap **greater** than $`H`$. In each resulting group $`B`$ let $`b`$ be its greatest position. Erase the whole group if

```math
   \sum_{(u,c)\in B} c\,2^{b-u}=0.
```

**Step 4.** Score the choice by the least **first** position greater than $`m`$ of a group that survives, capped at $`Hm`$. Use $`Hm`$ if no such group exists. A group starting at or below $`m`$ is ignored even if it crosses $`m`$.

Let $`T_H(m)`$ be the largest score over all the choices. This is a function of a finite list of integers.

**Candidate theorem.** For every sequence as above,

```math
 \boxed{\displaystyle
 \mu(\xi)=\max\left\{2,\ \sup_{H\ge8}\limsup_{m\to\infty}
                   \frac{T_H(m)}m\right\}
 =\max\left\{2,\ \limsup_{m\to\infty}
                   \frac{T_{H(m)}(m)}m\right\}.}
 \tag{1}
```

In the second formula one can use **any** integer choice $`H(m)\ge8`$ tending to infinity with $`H(m)^3=o(m)`$, for instance $`\max(8,\lfloor\log_2 m\rfloor)`$. Infinite exponents are allowed. In both formulas the scales $`m`$ can be restricted to any increasing sequence of integers with consecutive ratios tending to one. The formula is a limit law, with no asserted effective rate of convergence.

For fixed $`H`$, the number of positions inspected and the number of operations on integers are bounded independently of $`m`$ once the window has been supplied. Indeed, $`|W|=O(1+\log H)`$ by the gap ratio, with a constant depending on the sequence. A group has diameter at most

```math
 L=H^2|W|=O(H^2(1+\log H)).
 \tag{2}
```

Thus even the powers of two in the cancellation test have bounded exponents at fixed $`H`$. One can even take $`H`$ growing so slowly that the work per scale, given the window, is polynomial in the bit length of $`m`$. For example, take $`H`$ to be the maximum of eight and the integer cube root of the bit length of the bit length of $`m`$. For each of at most $`H`$ shifts there are at most $`(1+2|W|)^H`$ signed lists with zero padding and $`2H`$ choices of coefficient. The logarithm of the total number of choices is $`O(H^2\log(2+H))=o(\log\log m)`$. The position arithmetic and the local cancellation tests use integers of $`O(\log m)`$ bits by (2).

## 2. Reading an approximation off a gap

Let $`H`$ be fixed or vary as in (1). For one choice set $`Q_0=\sum_i c_i2^{-s_i}`$. The check in Step 2 and $`H^2 2^{-H}\le1/4`$ give $`|Q_0|\ge1/4`$. In the product $`Q_0\xi`$ retain all terms from $`n_j\le m/H`$ and all groups of Step 3 that start at or below $`m`$. Call their sum $`P_0`$. Each early term has position at most $`m`$, and each retained group ends at or before $`m+L`$. Hence $`2^{m+L}P_0`$ and $`2^{m+L}Q_0`$ are integers.

If the score is $`T`$, all unretained terms outside erased groups have positions at least $`T`$, also for $`n_j>Hm`$. Summing a geometric series for each shift gives

```math
 \left|\xi-\frac{P_0}{Q_0}\right|
 \le 8H^2\,2^{-T},
 \qquad
 0\lt |2^{m+L} Q_0|\le H^2\,2^{m+L}.
 \tag{3}
```

Here $`L=o(m)`$. Along any subsequence with $`T/m`$ bounded below by a positive constant, the reduced denominators tend to infinity by irrationality. Applying (3) to maximizing choices and using Dirichlet's theorem proves that both expressions on the right of (1) are at most $`\mu(\xi)`$.

## 3. A height calculation for moving powers of two

We use the [Schmidt–Schlickewei Subspace Theorem in its rational form](https://arxiv.org/pdf/math/0401362#page=3). In dimension $`r\ge2`$ choose at each of $`v=\infty,2`$ a basis of rational linear forms $`L_{v,i}`$. For any $`\varepsilon>0`$ the nonzero integer vectors $`y`$ satisfying

```math
 \prod_{v=\infty,2}\prod_{i=1}^{r}|L_{v,i}(y)|_v
 \le \|y\|_\infty^{-\varepsilon}
 \tag{4}
```

lie in finitely many proper rational linear subspaces. We normalize $`|2|_2=1/2`$. In applying (4), a vector of dyadic rationals may be multiplied by a power of two without changing the product. If every coordinate is a fixed finite sum of powers $`2^{O(N)}`$ with integer coefficients, we can clear the denominators this way with resulting norm $`2^{O(N)}`$. A product bounded by $`2^{-\eta N}`$ for a fixed $`\eta>0`$ then suffices. For an infinite sequence this gives one fixed nontrivial rational linear relation on a subsequence.

Let $`v_N\in\mathbb Z^d`$, $`d\ge1`$, along an infinite sequence of positive integers $`N\to\infty`$. Suppose that $`v_N/N\to\lambda`$ and

```math
 |a\cdot v_N|\longrightarrow\infty
 \qquad(0\ne a\in\mathbb Z^d).
 \tag{5}
```

Use the points $`X_N=(2^{-v_{1,N}},\ldots,2^{-v_{d,N}})`$ and the weight $`w(a)=a\cdot\lambda`$. For any nonzero rational Laurent polynomial $`R`$ let $`w_-(R),w_+(R)`$ be the minimum and maximum weights of its support. Then

```math
 \frac{\log_2|R(X_N)|_\infty}{N}\longrightarrow -w_-(R),
 \qquad
 \frac{\log_2|R(X_N)|_2}{N}\longrightarrow w_+(R).
 \tag{6}
```

Indeed, the finitely many actual exponents $`a\cdot v_N`$ separate by distances tending to infinity. At the real place the least exponent dominates and at two the greatest dominates. This also gives eventual nonvanishing, including when limiting weights tie.

**Height lemma.** Let $`P,Q`$ be relatively prime rational Laurent polynomials, $`Q\ne0`$. Write $`w_-,w_+`$ for the extreme weights of the union of their supports. With $`\operatorname{ht}(p/q)=\max(|p|,|q|)`$ in lowest terms, we have

```math
 \lim_{N\to\infty}\frac{\log_2\operatorname{ht}(P(X_N)/Q(X_N))}{N}
 =w_+-w_- .
 \tag{7}
```

The needed common-divisor estimate is a special case of the theorem of Corvaja–Zannier and Levin on the torus, as stated in [Levin and Wang, Theorem 1.12(a)](https://arxiv.org/pdf/1903.03876#page=6). We include the argument for this setting.

Multiply both polynomials by the same rational constant and Laurent monomial so they become relatively prime ordinary integer polynomials over $`\mathbb Q`$, with no common variable factor. This translates all weights equally. If one polynomial is zero, the other is now constant and (7) holds. Otherwise let $`G_N`$ be the positive odd part of the gcd of the two values after clearing powers of two. This does not depend on which common power of two is used. For nonzero dyadic values the elementary height identity is

```math
 \operatorname{ht}(P(X_N)/Q(X_N))
 =\frac{\max(|P(X_N)|_\infty,|Q(X_N)|_\infty)
          \max(|P(X_N)|_2,|Q(X_N)|_2)}{G_N}.
```

It follows by clearing denominators and dividing by the common power of two and then the odd gcd. By (6) it remains to show $`\log_2 G_N=o(N)`$.

Suppose $`G_N\ge2^{\eta N}`$ infinitely often for some $`\eta>0`$. Write $`p,q`$ for the degrees of $`P,Q`$. For a large fixed $`D`$ let $`V_D`$ be the rational span of all monomial multiples of $`P,Q`$ of total degree at most $`D`$. Put $`M_j=\binom{j+d}d`$. In the space of polynomials of degree at most $`D`$ we have

```math
 r=\dim V_D=M_{D-p}+M_{D-q}-M_{D-p-q},
 \qquad k=M_D-r .
```

Indeed the intersection of the two spaces of multiples consists of multiples of $`PQ`$ by coprimality. Consequently $`r\sim D^d/d!`$ and $`Dk=o(r)`$ by taking a second difference of the polynomial $`M_D`$, including $`k=0`$ for $`d=1`$.

Select a basis of $`V_D`$ from the indicated monomial multiples and evaluate it at $`X_N`$ to form a vector $`y_N`$. At infinity, order all $`M_D`$ monomials by increasing weight. At two, order them by decreasing weight. At each place separately put the basis in row echelon form for this order, resolving ties once and for all. These two invertible rational row operations supply the two bases of linear forms for (4). The pivots at one place are distinct. For a row with pivot $`a`$ its log absolute value divided by $`N`$ is bounded above by $`-w(a)+o(1)`$ at infinity or $`w(a)+o(1)`$ at two.

The contributions of the complete monomial lists cancel between the two places. Each pivot list omits just $`k`$ terms and $`|w(a)|\le D\|\lambda\|_\infty`$. Therefore the base-two logarithm of the product for $`y_N`$ in (4), divided by $`N`$, is at most

```math
 2kD\|\lambda\|_\infty+o(1).
```

Clear powers of two in $`y_N`$ and divide all coordinates by $`G_N`$. The vector is integral since multiplication by a monomial at $`X_N`$ changes only powers of two. Its norm is at most $`2^{O_D(N)}`$ and the product in (4) decreases by the factor $`G_N^r`$. Choose $`D`$ so large that $`r\ge2`$ and $`2kD\|\lambda\|_\infty\lt\eta r/2`$. Then (4) gives a fixed nonzero linear relation on a subsequence, contradicting (6) for the corresponding nonzero basis combination. This proves (7). ∎

## 4. A short quotient for every exceptional sequence

The following is the reason that a bounded search can be sharp. Continue with (5) and let $`S`$ be a fixed rational Laurent polynomial. Suppose that for some constants $`h>0`$ and $`t>2h`$ there are integers $`p_N,q_N`$, $`q_N>0`$, with

```math
 \max(|p_N|,q_N)\le2^{hN+o(N)},
 \qquad |S(X_N)-p_N/q_N|\le2^{-tN+o(N)} .
 \tag{8}
```

**Quotient lemma.** On an infinite subsequence there are fixed rational Laurent polynomials $`P,Q`$, $`Q\ne0`$, with

```math
 \frac{p_N}{q_N}=\frac{P(X_N)}{Q(X_N)}.
```

They may be chosen so that the least weight of $`Q`$ is zero and every weight of $`P,Q`$ is at most $`h`$. Every term of $`QS-P`$ has weight at least $`t`$ after collection.

*Proof.* Take the box $`A=\{0,\ldots,D-1\}^d`$ and let $`B`$ be the union of $`A`$ with all its translates by terms of the support of $`S`$. Since $`|B|/|A|\to1`$, fix $`D`$ with

```math
 (h-t)|A|+h|B|\lt0 .
 \tag{9}
```

Use the vector with coordinates $`p_N X_N^a`$ for $`a\in A`$ and $`q_N X_N^b`$ for $`b\in B`$. At the place two take coordinate forms. At infinity keep the second block and replace each entry in the first by

```math
 (p_N-q_N S(X_N))X_N^a .
```

These are independent fixed rational forms by the definition of $`B`$. The monomials cancel from the product of absolute values across the two places. Since the integers have 2-adic absolute values at most one, (8) bounds this product by

```math
 2^{N((h-t)|A|+h|B|)+o(N)} .
```

The vector can be made integral by a common power of two with resulting norm at most $`2^{O_D(N)}`$. By (4) and (9) there is a fixed relation $`p_N Q(X_N)=q_N P(X_N)`$ infinitely often. Its polynomial $`Q`$ is nonzero, since otherwise (6) contradicts the nontriviality of the relation. By (6) we may cancel common factors and take $`P,Q`$ relatively prime. By (7) their combined weight span is at most $`h`$.

After passing to a further subsequence the same term of $`Q`$ has the smallest actual exponent $`a\cdot v_N`$. Divide both polynomials by its monomial. Now the least weight of $`Q`$ is zero, the maximum weight in the union is at most $`h`$, and $`Q`$ has a constant term. The last assertion of the lemma follows from (6) and (8) applied to $`QS-P`$, or is vacuous if this polynomial vanishes. ∎

Note also that the nonconstant terms of this normalized $`Q`$ have actual exponents tending to positive infinity by (5). We may clear all its coefficient denominators by multiplying both polynomials by an integer.

## 5. From good approximations to gaps

Suppose $`2\lt t\lt\mu(\xi)`$. Choose $`\delta>0`$ small enough that $`t>2(1+\delta)`$. Take infinitely many approximations $`p/q`$ with $`|\xi-p/q|\lt q^{-t}`$, selecting a subsequence with $`N=\lfloor\log_2 q\rfloor`$ strictly increasing. Write $`B=t+1`$. Subtract the terms of $`\xi`$ with $`n_j\le\delta N`$ from both sides and disregard the tail with $`n_j>BN`$. The remaining target is

```math
 S_N=\sum_{\delta N\lt n_j\le BN}2^{-n_j}.
```

The rational after subtraction has a representation $`p_N/q_N`$ satisfying (8) with $`h=1+\delta`$ and $`S_N`$ in place of $`S(X_N)`$. Indeed the subtracted sum has denominator dividing $`2^{\lfloor\delta N\rfloor}`$, the rational is bounded, and the omitted tail is at most $`2^{1-BN}`$.

The number of positions in this window is bounded. Pass to a subsequence where it is constant, say $`l`$, and let $`n(N)=(n_{1,N},\ldots,n_{l,N})`$ list those positions. If $`l=0`$, a single shift zero with coefficient one already gives the required gap, as quantified below. Assume $`l>0`$.

We record all persistent bounded integer relations among these moving positions. After diagonal extraction, for each $`b\in\mathbb Z^l`$ either $`b\cdot n(N)`$ is eventually constant or its absolute value tends to infinity. This follows by choosing a constant subsequence if some integer repeats infinitely often, and otherwise using divergence in absolute value. The first kind form a subgroup $`\Lambda`$. It is saturated, since if a nonzero integer multiple of a sequence is eventually constant then so is the sequence. Hence $`\mathbb Z^l/\Lambda`$ is free abelian of rank $`d\ge1`$. Choose representatives $`b_1,\ldots,b_d`$ of a basis and put $`v_{j,N}=b_j\cdot n(N)`$.

Every nonzero integral combination of these new coordinates diverges in absolute value. They are $`O(N)`$, so we may pass to a further subsequence to get $`v_N/N\to\lambda`$. Expressing each standard basis vector modulo $`\Lambda`$ gives fixed $`a_i\in\mathbb Z^d`$ and $`c_i\in\mathbb Z`$ such that eventually

```math
 n_{i,N}=c_i+a_i\cdot v_N,
 \qquad S_N=S(X_N),\qquad
 S(X)=\sum_{i=1}^l 2^{-c_i} X^{a_i}.
 \tag{10}
```

In particular the quotient lemma applies without any independence assumption on the limiting ratios of positions.

Use its normalized $`Q=\sum_a d_a X^a`$ with integer coefficients. The shifts we shall test are

```math
 s_a=a\cdot v_N,\qquad\text{with coefficient }d_a.
```

Each shift is an integral combination of the positions in (10) with fixed coefficients. The least shift is zero, all the others tend to infinity and the greatest is at most $`(1+\delta)N+o(N)`$. Set

```math
 m=\lceil(1+3\delta)N\rceil .
 \tag{11}
```

If the scales are restricted as in Section 1, take the first allowed scale at least as large as (11). In either case $`m=(1+3\delta)N+o(N)`$.

The choice is admissible for **every sufficiently large fixed** $`H`$ and also for $`H=H(m)`$, for all sufficiently large indices on this subsequence. Indeed, the window contains all positions of (10), the shift bound follows from $`m/H\lt\delta N`$, and the number of shifts, their representation lengths and the coefficient magnitudes are bounded. The leading-part test holds since the constant coefficient is a nonzero integer and the sum of the absolute contributions from other shifts tends to zero. Also take $`H`$ large enough that $`Hm>BN`$.

To check the score, the products with positions at most $`\delta N`$ all lie strictly below $`m`$ for large $`N`$, and the products with positions greater than $`BN`$ all lie above $`tN`$. For the middle products use (10). Collect together the pairs with a given vector $`u=a+a_i`$. Their positions are

```math
 u\cdot v_N+c_i,
```

and their total contribution is the coefficient of $`X^u`$ in $`QS`$ times $`2^{-u\cdot v_N}`$. Each such collection is contained in one group of Step 3, since the offsets $`c_i`$ are fixed and we can take $`H`$ larger than all their differences. Several collections may be in the same group. A collection with zero total has no effect on the erasure test for its group.

By the quotient lemma, every nonzero coefficient in $`QS=P+(QS-P)`$ has weight at most $`1+\delta`$ or at least $`t`$. In the first case all positions in that collection are below $`m`$ for large $`N`$. In the second they are at least $`tN-o(N)`$. Thus a surviving group starting past $`m`$ must contain a position at least $`tN-o(N)`$, and by (2) its start is also at least $`tN-o(N)`$. This argument includes the empty middle window with $`Q=1`$, when there are only the early and late positions.

Consequently in either version of (1) the limit superior of the scores divided by $`m`$ is at least $`t/(1+3\delta)`$, in the fixed case for all sufficiently large $`H`$ depending on the extracted data. Letting $`\delta`$ decrease to zero and then $`t`$ increase to $`\mu(\xi)`$ proves (1). If $`\mu(\xi)=2`$, Section 2 and the explicit baseline already give equality. ∎
