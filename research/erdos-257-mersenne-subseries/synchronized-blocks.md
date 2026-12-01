# Dyadic targets surviving synchronized blocks

Write $w_n=1/(2^n-1)$ and $R_d=\sum_{n>d}w_n$. At depth $d$ the surviving intervals are the translates of $[0,R_d]$ by all prefix subsums of the first $d$ weights. The intersections over all depths form the achievement set. Each $w_n$ exceeds $R_n$, as follows by expanding the geometric series and comparing each harmonic separately. The first harmonic gives equality, and every higher harmonic contributes strictly more at index $n$ than in its tail. Consequently a surviving prefix is unique.

**Theorem.** Fix a positive integer $J$. If $N$ is a positive multiple of $L_J=\mathrm{lcm}(1,\ldots,J)$, the dyadic target $2^{-N}$ survives through depth $d=(J+1)N$. Its unique prefix sum $S$ satisfies

```math
 (1-\sigma)2^{-d}\le 2^{-N}-S\le 2^{-d}\lt R_d,
 \qquad \sigma=\sum_{h\ge2}\frac{1}{2^h-1}\le\frac23 .
```

Here the upper bound on $\sigma$ follows from $2^h-1\ge(3/4)2^h$ for $h\ge2$. Taking $N=L_J$ gives survival depth at least $(1+o(1))N\log N$ along this sequence, by the prime number theorem in the form $\log L_J\sim J$. Both $d$ and the denominator $2^N$ change. In particular this gives an obstruction to any uniform exclusion-depth bound linear in the bit length of the denominator for all the targets $2^{-N}$.

## Construction

For each block index $j$ construct an infinite periodic binary word $u_j$ and put

```math
 C_j(h)=\sum_{r\ge1}u_j(r)2^{-hr}.
```

Set $C_0(h)=0$. Choose $u_1$ to be all ones. For $j\ge2$ let $u_j$ be the binary expansion of

```math
 s_j=1-\sum_{h=2}^{j} C_{\lfloor j/h\rfloor}(h),
 \qquad s_1=1.
```

Every term on the right uses a word already constructed. Its sum lies between zero and $\sigma$, so $1-\sigma\le s_j\le1$. Each $u_j$ can be chosen with period dividing $L_j$. Indeed, for a word of period $t$, $C_i(h)$ has denominator dividing $2^{ht}-1$. For $i=\lfloor j/h\rfloor$ the induction hypothesis gives $t\mid L_i$, and $hL_i=\mathrm{lcm}(h,2h,\ldots,ih)$ divides $L_j$. Every summand is therefore an integer multiple of $1/(2^{L_j}-1)$. The same holds for $s_j$. The length-$`L_j`$ binary representation of $(2^{L_j}-1)s_j$, padded with zeros on the left, repeats to represent $s_j$. This also accommodates $s_j=1$.

With $z=2^{-N}$, skip the first $N$ indices. In block $j$, select $jN+r$ when $u_j(r)=1$, for $1\le r\le N$ and $1\le j\le J$. For the rest of this proof put $C_i(h)=0$ for $i>J$. Since all retained words have period dividing $N$, their first $N$ digits contribute $(1-z^h)C_j(h)$ in harmonic $h$. Expanding the exact Mersenne weights and grouping geometric intervals gives

```math
 \begin{aligned}
 S
 &=\sum_{j=1}^{J}\sum_{h\ge1} C_j(h)(z^{jh}-z^{(j+1)h})
 \\ &=(1-z)\sum_{m\ge1}z^m \sum_{h=1}^{m} C_{\lfloor m/h\rfloor}(h).
 \end{aligned}
```

All terms in the grouped intervals are nonnegative. For $m\le J$ the inner sum is exactly one by construction. For $m>J$ the $h=1$ term vanishes and the remaining sum lies in $[0,\sigma]$. Subtracting from $z=(1-z)\sum_{m\ge1}z^m$ gives the two residual bounds. The strict inequality $2^{-d}<R_d$ follows already from the first harmonic and the positivity of the others. This proves the theorem.

## Why exact period alignment stops

In this construction $s_p-s_{p-1}=-1/(2^p-1)$ for every prime $p$, because only the floor at the new divisor $p$ changes. If the words through index $J$ all have period dividing a fixed $N$, both coefficients on the left belong to the grid with denominator $2^N-1$ for $p\le J$. Thus $2^p-1$ divides $2^N-1$, which forces $p\mid N$. No fixed positive $N$ can synchronize all blocks. The prime product also gives $\log N\ge(1+o(1))J$ for any such family with $J$ tending to infinity. The sufficient choice $N=L_J$ attains this first-order cost.

The next question is whether one can use the phases of words whose periods do not divide $N$, and control the carries at the block boundaries. The theorem supplies no fixed rational target at infinite depth.
