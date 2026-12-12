# Providing enough representations in adjacent blocks

Fix $`0\lt\eta\lt1/10`$ and a probability density $`f`$ on $`[0,1]`$ constant on $`L`$ equal cells. Extend it by zero. Suppose

```math
 (f*f)(x)\ge\beta\gt0\qquad(2\eta\le x\le1-\eta).
```

We will obtain a graph as in the [covering lemma](cover.md), with $`M=LQ`$ arbitrarily large, at most $`8\eta M`$ integers in $`[0,M)`$ that are not good, and

```math
 \frac{|V|}{\sqrt{Mg}}\le\sqrt{\frac{2}{(1-2\eta)\beta}} .
```

The graph construction adapts [the placement of quasi-Sidon marks](https://github.com/1337isnot1337/solved-conjectures/blob/64c2960a0fb055a4624030c1a9952e9e24516041/research/erdos-819-quasi-sidon/sharp/packing.md). For coverage we need **lower** bounds on the typical number of edges per sum, and we keep adjacent sums in the same bucket.

## The input and the random marks

Take a large fixed integer $`t\ge4`$ and use the [sparse difference lemma with its digit proof](https://github.com/1337isnot1337/solved-conjectures/blob/64c2960a0fb055a4624030c1a9952e9e24516041/research/erdos-819-quasi-sidon/sharp/sparse.md). For arbitrarily large $`Q`$ we get $`t`$ sets $`A_i`$ in $`\mathbb Z/Q\mathbb Z`$, each of size $`n\sim\sqrt Q`$ with $`n^2\le Q`$. For $`i\ne j`$ all but $`o(Q)`$ pairs in $`A_i\times A_j`$ have a sum uniquely represented within that product. Also $`|A_i-A_j|=o(\varphi(Q))`$ for **all** $`i,j`$, including equal labels, where $`\varphi`$ denotes the totient. These are the only properties needed from that lemma.

Use vertices $`(i,x)`$ for $`x\in A_i`$. Join pairs with distinct labels whose sums are unique as above. Write $`e_0\sim\binom t2 Q`$ for their number as $`Q`$ grows with $`t`$ fixed. Let $`w_k`$ be the masses of the cells of $`f`$, indexed from zero. Choose independently a common uniform unit $`U`$ modulo $`Q`$, uniform translations $`b_i`$ modulo $`Q`$ and cell indices $`d_i`$ with law $`w`$. With $`[\,\cdot\,]_Q`$ taking representatives in $`[0,Q)`$, put

```math
 h_{(i,x)}=Qd_i+[Ux+b_i]_Q .
```

Write $`Z_s`$ for the edge count at exact integer sum $`s`$. Conditional on $`U`$, the marks at the ends of any edge are independent with mass $`w_i/Q`$ at each position in cell $`i`$. Write $`s=kQ+r`$ with $`0\le r\lt Q`$ and extend $`w`$ by zero. The conditional probability of sum $`s`$ is

```math
 \frac{(r+1)(w*w)_k+(Q-1-r)(w*w)_{k-1}}{Q^2}
 =\frac{1}{M}(f*f)\left(\frac{s+1}{M}\right).
```

On the left $`w*w`$ is discrete convolution. The two numerators count pairs of residue representatives with sums $`r`$ and $`r+Q`$. The right side follows by convolving two cell indicators, which gives a triangle. Each unordered label pair contributes at most one edge to $`Z_s`$ by modular uniqueness. Disjoint label pairs have independent contributions given $`U`$. At most $`O(t^3)`$ ordered pairs of contributions share a label. Thus

```math
 \mathbb E[Z_s\mid U]=\frac{e_0}{M}(f*f)\left(\frac{s+1}{M}\right),
 \qquad \mathop{\mathrm{Var}}(Z_s\mid U)=O(t^3).
```

## Controlling shared buckets

Take a fixed integer $`B\ge 1/\eta`$. For an edge between $`v=(i,x)`$ and $`z=(j,y)`$, delete it if there are edges $`vz'`$ and $`zv'`$, other than the choice of the given edge twice, whose mark sums differ by $`|\delta|\lt B`$. Use the original graph when deciding deletions.

To bound the cost put $`D_{i'j'}=A_{i'}-A_{j'}`$. For $`v'=(i',x')`$ and $`z'=(j',y')`$, rearranging the difference modulo $`Q`$ gives

```math
 U(x-y)+b_i-b_j-\delta\in U D_{i'j'}+b_{i'}-b_{j'} .
```

If $`(i',j')\ne(i,j)`$, some translation has coefficient $`\pm1`$ or $`\pm2`$, because $`i\ne j`$. Condition on $`U`$ and the other translations. The chance of membership, allowing **all** the other vertices of those labels, is at most $`2|D_{i'j'}|/Q=o(1)`$. For the original ordered labels and nonzero $`\delta`$, we need $`x-y-U^{-1}\delta\in D_{ij}`$. Each value of $`U^{-1}\delta`$ has at most $`\gcd(\delta,Q)\le|\delta|`$ preimages, so the probability is at most $`B|D_{ij}|/\varphi(Q)=o(1)`$. For the original ordered labels and zero shift, $`x+y'=x'+y`$ modulo $`Q`$. Uniqueness for the witness edge $`vz'`$ forces $`x=x',y=y'`$, the excluded choice.

There are only finitely many labels and shifts for fixed $`t,B`$. The expected number deleted is $`o_{t,B}(Q)`$. In the remaining graph the ends of any edge have no second common incident bucket. Each bucket is a matching, since if two edges through one vertex were in one bucket we could use one of them as the given edge and also as one of the two witnesses.

## How many sums fall short?

Call $`s\in[0,M)`$ central if $`2\eta\le(s+1)/M\le1-\eta`$. Take

```math
 a=\frac{t^2\beta}{2L},\qquad
 g=\lfloor(1-\eta)a\rfloor,\qquad g'=(1-\eta/2)a .
```

For large enough $`t`$ and then large $`Q`$, every central conditional mean is at least $`g'`$, and $`g\ge(1-2\eta)a`$. If $`Z'_s`$ is the number surviving, Cauchy–Schwarz and the deletion bound give

```math
 \mathbb E\sum_{s\ \mathrm{central}}(g'-Z'_s)_+
 \le O(Mt^{3/2})+o_{t,B}(Q).
```

Indeed before deletion each expected deficit is at most the conditional standard deviation, and each deletion raises the sum by at most one. A central sum with $`Z'_s\lt g`$ costs at least $`g'-g\ge\eta a/2`$. Taking $`t`$ sufficiently large depending on $`L,\beta,\eta`$ and then $`Q`$ sufficiently large, the expected number of such sums is at most $`\eta M`$. Fix a realization with at most that many. Retain exactly $`g`$ edges at each other central sum and no other edges.

Of the $`M`$ candidate indices $`m`$, at most $`3\eta M+3`$ have $`m-1`$ or $`m`$ outside the central interval. At most $`2\eta M`$ encounter a central sum we dropped, and at most $`M/B+1`$ cross a bucket boundary. This gives the asserted $`8\eta M`$ bound for large $`M`$. Finally $`|V|=tn`$ and $`n^2\le Q`$ give the claimed size bound.
