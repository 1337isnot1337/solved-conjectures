# At most one repeated pair in a bounded arithmetic progression

## Theorem

Fix an integer $`H\ge3`$. For all sufficiently large $`N`$, the integers in $`[1,N]`$ admit a coloring with at most

```math
\exp\left(C_H\frac{\log N}{\log\log N}\right)
```

colors with the following property. Take any integers $`u,d`$ with $`d\ne0`$. Among the terms $`u+jd`$ with $`0\le j\le H`$ lying in the interval, at most one unordered pair of distinct terms has the same color.

In particular, every progression of a fixed length $`k\ge4`$ receives at least $`k-1`$ distinct colors. Also, in a fixed increasing integer pattern of even length at least four, equality of colors at every pair of symmetric positions is impossible. Take $`H`$ at least the span of the pattern and translate its first index to zero. This proves Conjectures 1.6, 1.14 and 1.21 of [Deng, Tidor and Zhao](https://doi.org/10.1017/S0305004125000106). For [Erdős 160](https://www.erdosproblems.com/160) this gives the subpolynomial upper bound. The order of the minimum number of colors is a separate question.

The proof has two parts. A squared norm detects that the outer pair of a symmetric progression is farther from the center. In many blocks this produces two **ordered** vectors of norms. We show how each vector, given only its own entries, can specify a small set of blocks such that some differing block is specified on at least one of the two sides.

## 1. Choosing positions from one set at a time

**Lemma.** For all large $`m`$ one can assign to each subset $`A\subseteq[m]`$ a set $`T(A)\subseteq[m]`$ of size $`O(m^{3/4})`$, so that

```math
A\subseteq B,\qquad |B\setminus A|\ge m^{11/12}
\quad\Longrightarrow\quad
(B\setminus A)\cap(T(A)\cup T(B))\ne\varnothing .
\tag{1}
```

The union in (1) matters. Neither side needs to find a difference by itself.

**Proof.** Put $`\delta=m^{-1/12}`$ and $`l=\lceil m^{2/3}\rceil`$. First fix $`\alpha,\beta\ge0`$ with $`\alpha+\beta=1-\delta/2`$. We will provide a choice of a length-$`l`$ list $`L(X)`$ outside each set $`X`$ of size at most $`\alpha m`$, and a length-$`l`$ list $`R(Y)`$ outside each set $`Y`$ of size at most $`\beta m`$. These choices will have the property

```math
L(X)\not\subseteq Y\quad\text{or}\quad R(Y)\not\subseteq X .
\tag{2}
```

Containment of a list means containment of every entry. Repetitions are allowed.

Sample independently

```math
M_L=\left\lceil (1-\alpha)^{-l}\exp(\delta l/6)\right\rceil
```

left lists, each made of $`l`$ independent uniform elements of $`[m]`$. Make a right family in the same way with $`\beta`$ in place of $`\alpha`$. Retain the indices even for identical lists.

For fixed $`X`$ the expected number of left lists entirely outside $`X`$ is at least $`\exp(\delta l/6)`$. By the binomial lower tail, the probability that there are fewer than $`\exp(\delta l/6)/2`$ is at most $`\exp(-\exp(\delta l/6)/8)`$. For fixed $`Y`$ the expected number of left lists entirely inside $`Y`$ is at most

```math
2\exp(\delta l/6)\left(\frac{\beta}{1-\alpha}\right)^l
\le 2\exp(-\delta l/3),
```

since $`\beta/(1-\alpha)\le1-\delta/2`$. For $`t=\lceil8m/(\delta l)\rceil`$, the probability of at least $`t`$ such lists is at most

```math
\big(2\exp(-\delta l/3)\big)^t
\le \exp(-\delta lt/4)\le e^{-2m}
```

for large $`m`$, by a union bound over sets of $`t`$ indices. The same estimates hold on the other side with the roles interchanged. Since there are at most $`2^m`$ sets per test, fix families satisfying all four bounds simultaneously.

Orient every edge between the two index sets independently and fairly. For each $`X`$ we want a left index whose list lies outside $`X`$ and whose edges to **all right indices with list inside** $`X`$ point to the right. Each available left index succeeds with probability at least $`2^{-t}`$. For this fixed $`X`$ these trials use disjoint edges, so the probability of no choice is at most

```math
\exp\left(-2^{-t}\exp(\delta l/6)/2\right).
```

Here $`\delta l\ge m^{7/12}`$ and $`t=O(m^{5/12})`$. The same bound holds for each $`Y`$ wanting a right index pointing to all left indices inside $`Y`$. A union bound over all sets on both sides gives one orientation with choices for everyone. Choose one such index per set. If both containments excluded by (2) held, the edge between the chosen indices would have to point in both directions. This proves (2).

Use these fixed rules for every $`\alpha`$ that is a nonnegative multiple of $`\delta/4`$ at most $`1-\delta/2`$, setting $`\beta=1-\delta/2-\alpha`$. Let $`T(A)`$ contain the entries of $`L(A)`$ and $`R([m]\setminus A)`$ for all rules where the respective choice is defined. Its size is $`O(l/\delta)=O(m^{3/4})`$.

For (1), take $`X=A`$ and $`Y=[m]\setminus B`$. Round $`|X|/m`$ up to a multiple of $`\delta/4`$ for $`\alpha`$. Since $`|X|+|Y|\le(1-\delta)m`$, both choices exist for this rule. By (2) at least one list contains an element outside both sets. This element belongs to $`B\setminus A`$, proving the lemma.

## 2. Keeping equal pairs affine in digits

Take any base $`q`$ relatively prime to $`H!`$. We give a digit color from a bounded palette depending only on $`H`$. For $`0\le z\lt q`$ record

* $`z\bmod H!`$ and $`\lfloor4Hz/q\rfloor`$,
* $`\lfloor\log_\gamma(z+1)\rfloor`$ and $`\lfloor\log_\gamma(q-z)\rfloor`$, each reduced modulo $`P`$, where
  $`\gamma=1+1/H`$ and $`P=2+\lceil\log_\gamma(1+2H)\rceil`$.

The last two tests use the idea of measuring distance to the end of the digit interval in [Shi and Dong, Lemma 5.3](https://arxiv.org/pdf/2607.20752v2). In particular two positive distances with ratio between $`\gamma`$ and $`1+2H`$ cannot have the same recorded logarithm. The larger minus the smaller floored logarithm is at least one and less than $`P`$.

Suppose the numbers on an integer progression are written with the same number of base-$`q`$ digits. We only need the terms at the indicated positions in $`[0,H]`$. Suppose the digits of these terms agree in digit color at every place within a triple of positions, or within each of two disjoint pairs. We claim that **at every digit place the actual digits of the indicated terms are affine in their position indices over the integers**.

For a triple $`a\lt b\lt c`$, first look at the units digits $`z_a,z_b,z_c`$. Then

```math
(b-a)(z_c-z_a)\equiv(c-a)(z_b-z_a)\pmod q.
```

Both products have absolute value less than $`q/4`$ by the bin test, so they are equal. The slope $`(z_b-z_a)/(b-a)`$ is integral by the residue test.

For two pairs write them as $`(a,b),(c,e)`$ with $`a\lt b`$, $`c\lt e`$ and $`a\lt c`$. Put $`s=b-a`$, $`t=e-c`$ and $`w=c-a`$. Again $`h=(z_b-z_a)/s`$ is integral. The two within-pair differences give

```math
t(z_b-z_a)\equiv s(z_e-z_c)\pmod q .
```

The bin test again gives equality, hence $`z_e-z_c=th`$. The other relation gives $`z_c\equiv z_a+wh\pmod q`$ since $`s`$ is invertible modulo $`q`$.

It remains to exclude wrapping between the two pairs. We can assume $`h\ge0`$ by reflecting the four digits about $`(q-1)/2`$ if necessary. This preserves the within-pair distance bounds and interchanges the two boundary tests. We have $`wh\lt q`$ by the bound on $`sh`$. If wrapping occurs then $`h>0`$, $`z_c=z_a+wh-q`$ and the positive integers

```math
r=q-z_b,\qquad v=z_c+1
\quad\text{satisfy}\quad r+v=(w-s)h+1 .
```

In particular $`w>s`$. If $`r\ge v`$, then $`(w-s)h/2\le r\le(w-s)h`$, and the ratio $`(q-z_a)/(q-z_b)=1+sh/r`$ lies between $`\gamma`$ and $`1+2H`$. If $`v\ge r`$, the same conclusion holds for $`(z_e+1)/(z_c+1)=1+th/v`$. Both contradict the boundary tests. Thus there is no wrap.

In either case the units digits have integer intercept and slope. Subtracting them and dividing by $`q`$ preserves the affine progression on the indicated positions, since the slope difference is divisible by $`q`$ by the congruence on the first pair and coprimality. The intercept difference is then divisible by $`q`$ as well. Iteration proves the claim for every place.

## 3. The coloring

Let $`m`$ tend to infinity with $`H`$ fixed. Put

```math
n=\lceil\log m\rceil,\qquad
q=1+H!\left\lfloor\frac{m^{1/100}}{H!}\right\rfloor,\qquad
N_m=q^{mn}.
```

Translate $`[1,N_m]`$ to $`[0,N_m-1]`$. Use $`mn`$ digits including leading zeros, arranged in $`m`$ blocks of $`n`$ digits. Denote the block vectors by $`x_i`$, and put

```math
A_i=\|x_i\|_2^2,\qquad K=n(q-1)^2\le m^{1/25}
```

for large $`m`$. Use the following information as the color.

1. Record all the digit colors of Section 2 and all $`m`$ block norms squared.
2. On the words of $`m`$ blocks, use an auxiliary coloring that distinguishes any two distinct words differing in at most $`r=\lfloor m^{49/50}\rfloor`$ blocks. Greedy coloring suffices with at most $`2^m(q^n)^r`$ colors, by bounding the size of each closed ball in the block Hamming distance.
3. For each integer $`1\le j\le K`$ form $`A(j)=\{i:A_i\ge j\}`$. Record the **full digit blocks** at the positions in the union of all $`T(A(j))`$ from Section 1, in increasing order. The positions are determined by the recorded norms. There are at most $`O(Km^{3/4})`$ of them.

Suppose there are two different equal-color pairs. If they meet, there is an equal-color triple. By Section 2 its three digit vectors have the form $`u_0+jv`$ with $`v\ne0`$. Their total squared norms are equal, which is impossible for a quadratic polynomial with positive leading coefficient at three distinct inputs.

Otherwise use the notation $`(a,b),(c,e)`$ of Section 2. The four digit vectors are again $`u_0+jv`$ for a single $`v\ne0`$. Equality of the total squared norms within each pair forces $`a+b=c+e`$ by subtraction. Thus $`a\lt c\lt e\lt b`$. Write $`A_i`$ for the inner pair's common block norms squared, $`B_i`$ for the outer pair's, and $`v_i`$ for the block slopes. Applying the same quadratic identity within each block gives

```math
B_i-A_i=\frac{(b-a)^2-(e-c)^2}{4}\,\|v_i\|_2^2 .
\tag{3}
```

Consequently $`A_i\le B_i`$, with strict inequality exactly at the blocks where **both** pairs change. There are more than $`r`$ such blocks by the auxiliary coloring on the inner pair. Each contributes to at least one difference $`B(j)\setminus A(j)`$, where $`B(j)`$ is defined as in step 3. For some $`j`$,

```math
|B(j)\setminus A(j)|\ge (r+1)/K
\ge m^{49/50-1/25}\ge m^{11/12}.
```

By (1), at least one changed block was recorded in full by the inner pair or by the outer pair. The colors within that pair differ, a contradiction.

## 4. Cost and interpolation

The logarithm of the number of colors is at most

```math
O_H(mn)+m\log(K+1)+m\log 2
+\big(r+O(Km^{3/4})\big)n\log q
=O_H(m\log m).
```

Here the last term is $`o(m\log m)`$ because $`K\le m^{1/25}`$ and $`r\le m^{49/50}`$. The words recorded in step 3 can be padded to the common upper bound on their length. We have $`\log N_m\sim m(\log m)^2/100`$. In particular $`\log N_{m+1}/\log N_m\to1`$ and the sizes eventually increase. Restricting the next available coloring to the desired interval proves the theorem for every sufficiently large $`N`$.
