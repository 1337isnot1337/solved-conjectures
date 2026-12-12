# Computing the continuous optimum to arbitrary precision

Here are finite brackets for the constants in the [limit theorem](README.md). They apply also when the denominations have either sign, with no prescribed bound on their magnitudes. No efficiency is claimed.

Fix $`h\ge2`$ and let $`B=B_h(S)`$. For $`L`$ large and $`r\ge h`$ with $`hr\le L`$, put

```math
 b_L=L\sup_w\min_{0\le k\lt L}(w^{*h})_k
```

over finitely supported probability vectors on the integers, confined to $`\{0,\ldots,L-1\}`$ for $`S=[0,1]`$. This is discrete convolution. We have $`0\le b_L\le1`$.

## Two inequalities

Write $`m=\lceil(hr)^{1/h}\rceil`$. Then

```math
 \frac{b_L}{(1+h(h/L)^{1/h})^h}
 \le B\le
 \frac{(1+hm/L^{1/h})^h}{1-(h-1)/r}\,b_L .
```

For example, take $`r=\lfloor L^{1/(h+1)}\rfloor`$ for sufficiently large $`L`$. The width tends to zero at rate $`O_h(L^{-1/(h+1)})`$.

**Spreading a vector.** Given $`w`$, put $`c=L\min_{0\le k\lt L}(w^{*h})_k`$. Form a density by spreading the masses uniformly in the corresponding cells $`[j/L,(j+1)/L)`$. The density of its convolution power is

```math
 L\sum_k(w^{*h})_k\,K_h(Lx-k),
```

where $`K_h`$ is the sum density of $`h`$ independent uniforms on $`[0,1]`$. This density has support in $`[0,h]`$ and its integer translates sum to one almost everywhere, since the fractional part of the sum is uniform already from the first summand. On $`[h/L,1]`$ almost every contributing index lies between zero and $`L-1`$, so the displayed density is at least $`c`$ there.

Repair $`[0,h/L]`$ by adding mass $`(ch/L)^{1/h}/\Gamma(1+1/h)`$ with the scaled power density from the [main proof](README.md) on that interval. Its own convolution power suffices on the missing part. The mass added is at most $`h(h/L)^{1/h}`$. Indeed $`\Gamma(1+1/h)\ge1/h`$ by integrating $`e^{-t}t^{1/h-1}/h`$ on $`(0,1)`$ for $`h\ge3`$, and directly for $`h=2`$. Normalizing and taking the supremum proves the first inequality.

**Discretizing a measure.** Let $`X_1,\ldots,X_h`$ be independent with a common feasible law at level $`b`$. Round each $`LX_i`$ down, then independently add a uniform integer in $`\{0,\ldots,r-1\}`$. Denote the resulting common law by $`a`$ and the sum law of all the noises by $`d`$. With zero extensions,

```math
 \sum_j(d_j-d_{j+1})_+\le1/r,\qquad
 \sum_j\min_{0\le v\lt h}d_{j+v}\ge1-(h-1)/r.
```

The first inequality holds for one uniform and is preserved by convolution with a probability. The second follows by bounding the drop from $`d_j`$ to the minimum by the sum of the next $`h-1`$ positive drops and summing over $`j`$.

On $`\lfloor L\sum_iX_i\rfloor=j`$, the sum of the integer parts is $`j-v`$ for some $`0\le v\lt h`$. Each such event indexed by $`0\le j\lt L`$ has probability at least $`b/L`$. Thus for $`h(r-1)\le k\lt L`$,

```math
 (a^{*h})_k\ge\frac bL\sum_{j=0}^{L-1}\min_{0\le v\lt h}d_{k-j+v}
 \ge \frac bL(1-(h-1)/r).
```

The sum contains every nonzero term since $`d`$ is supported on $`[0,h(r-1)]`$. In the nonnegative version truncate the law above $`L-1`$. This changes none of these coefficients since all indices are nonnegative. Do not truncate in the integer version.

Add weight $`L^{-1/h}`$ at each distinct index $`m^i z\lt L`$ for $`0\le i\lt h`$, $`0\le z\lt m`$. Every initial missing index can be represented with $`h`$ such terms by base $`m`$ expansion, so its coefficient is now at least $`1/L`$. The added mass is at most $`hm/L^{1/h}`$. Normalize and take the supremum over $`b`$ to get the second inequality.

## Why the search is finite even for signed locations

Restrict the weights to denominator $`D`$, calling the resulting optimum $`b_{L,D}`$. Round the weights down, then distribute the missing units among distinct indices with positive fractional remainders. The sup-norm change is at most $`1/D`$. By telescoping the convolution powers the change of every coefficient is at most $`h/D`$. Hence

```math
 b_{L,D}\le b_L\le b_{L,D}+hL/D.
```

For $`S=[0,1]`$ the grid is finite. For $`S=\mathbb R`$ write a denominator-$`D`$ probability as the empirical law of $`D`$ possibly repeated integers $`x_i`$. There are only finitely many equations of the form

```math
 x_{i_1}+\cdots+x_{i_h}=k,
 \qquad 1\le i_j\le D,\quad 0\le k\lt L .
```

Enumerate their subsystems and decide integer solvability by Smith normal form. For each solvable system count its equations separately for each right side, treating ordered index tuples as separate even when the left sides coincide as linear forms. Maximize the smallest count and multiply by $`L/D^h`$. This is exactly $`b_{L,D}`$. Every point satisfies one of the listed systems consisting of all its true equations, and any further equations satisfied by a solution can only help. This removes any need to guess a diameter bound. For example $`D=L^2`$ now gives finite brackets converging to the claimed coefficient.
