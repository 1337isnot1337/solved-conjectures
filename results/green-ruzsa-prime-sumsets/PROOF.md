# More sumsets than predicted modulo a prime

Let $`p`$ be prime. Write $`SS(\mathbb Z_p)`$ for the family of distinct subsets of $`\mathbb Z/p\mathbb Z`$ of the form $`A+A`$, allowing the same summand twice. In the [concluding remarks of Green and Ruzsa, p. 7](https://people.maths.ox.ac.uk/greenbj/papers/sumsets-sumfreesets.pdf#page=7), the authors predict

```math
                        |SS(\mathbb Z_p)|=O(p^2 2^{p/3}).
```

**Theorem.** Put $`\alpha=(7/12)\log_2(3/2)>1/3`$. For all sufficiently large primes,

```math
                |SS(\mathbb Z_p)|\gg
                   \frac{p^{2+\alpha}}{(\log p)^2}\,2^{p/3}.
```

In particular $`|SS(\mathbb Z_p)|/(p^{7/3}2^{p/3})\to\infty`$. This disproves the prediction. It is consistent with the authors' upper bound $`2^{p/3+o(p)}`$.

The extra factor comes from **different cuts of the same word**. Two translates concatenate the pieces into exactly the original word in one interval. Near zero, sums within the cut word can record extra bits without changing that interval. We first count these bits, then recover the usual translation and dilation factors.

## 1. Two translates

Write $`p=3m+s`$ with $`s=1`$ or $`2`$. All intervals of integers below are inclusive. Use the parameters

```math
 L=\left\lfloor\frac{7}{12}\log_2 m\right\rfloor,\qquad
 K=\lceil 40\log_2 m\rceil,\qquad
 H=[L,2L-1],\qquad J=[2m,3m-1].
```

For a binary word $`C=(C_0,\ldots,C_{m-1})`$ and an integer $`m/5\le t\le m/4`$, set

```math
 B_t=\{j\in[0,m-1]:C_{(j+t)\bmod m}=1\},\qquad
 x=m+t,\quad y=2m+t,\qquad
 A_t=B_t\cup\{x,y\}.
```

Let $`D_t=A_t+A_t`$ in $`\mathbb Z_p`$. There are two useful identities for large $`m`$.

* If $`C_{2t}=1`$, then $`1_{D_t}(2m+i)=C_i`$ for every $`0\le i\lt m`$.
* For $`z\in H`$,
```math
                    1_{D_t}(z)=\max(C_{s+z},1_{B_t+B_t}(z)). \tag{1}
```

Indeed $`B_t+B_t`$ lies in $`[0,2m-2]`$. In $`J`$ the first $`t`$ positions receive the last $`t`$ bits of $`B_t`$ via $`x+B_t`$, and the remaining positions receive its first $`m-t`$ bits via $`y+B_t`$. This restores $`C`$. The three other possible sums are

```math
                 2x=2m+2t,\qquad x+y\equiv2t-s,\qquad
                 2y\equiv m+2t-s\pmod p .
```

Only $`2x`$ lies in $`J`$, at a bit already present under the stated condition. None lies in $`H`$. For $`z\in H`$ the only possible contribution besides $`B_t+B_t`$ is from $`y+B_t`$ wrapping around, at index $`m+s+z-t`$ of the cut word. This is bit $`C_{s+z}`$, proving (1).

## 2. Extra choices for a fixed word

Let $`h`$ maximize $`\binom{L}{h}2^h`$. Consecutive-term ratios and the binomial theorem give

```math
               h\le 2L/3+1,\qquad \binom{L}{h}2^h\ge 3^L/(L+1). \tag{2}
```

Insist on $`C_0=C_{m-1}=0`$ and exactly $`h`$ zeros in the block $`s+H`$. Fix any such pattern in those $`L+2`$ specified positions. All other bits are independent and fair. Put

```math
                           Z=\{z\in H:C_{s+z}=0\}.
```

Choose a set $`T`$ of $`\gg m/L`$ values of $`t`$ in the indicated range, spaced at least $`2L`$ apart. For any given $`W\subseteq Z`$, consider the following event at $`t\in T`$.

1. $`C_{2t}=1`$.
2. $`0\in B_t`$ and $`B_t\cap[1,L-1]=\varnothing`$.
3. $`B_t\cap Z=W`$.

These requirements specify $`1+L+h`$ fair bits. They concern positions in $`[t,t+2L-1]`$ and the single position $`2t`$. The intervals are disjoint for distinct trials, the single positions are distinct and all are to the right of every interval for large $`m`$. None is among the originally specified positions. Thus the trials are independent. The probability that **some** $`W`$ has no successful trial is at most

```math
  2^h\exp\big(-|T|\,2^{-1-L-h}\big)=o(1), \tag{3}
```

since $`L+h\le(35/36)\log_2 m+1`$. On success the sumset $`B_t+B_t`$ agrees with $`B_t`$ throughout $`H`$, as any two positive members sum to at least $`2L`$. By (1) we get $`D_t\cap Z=W`$.

We will also need every $`B_t+B_t`$, $`t\in T`$, to contain

```math
                            I=[K,2m-2-K].
```

For any $`u\in I`$ there are at least $`\lfloor K/2\rfloor`$ disjoint pairs of distinct indices in $`[0,m-1]`$ with sum $`u`$. Rotation permutes the indices. Discarding pairs touching any of the $`L+2`$ specified bits leaves at least $`\lfloor K/2\rfloor-L-2`$ independent pairs. The probability that the condition fails for some $`t,u`$ is at most

```math
                2m^2(3/4)^{\lfloor K/2\rfloor-L-2}=o(1). \tag{4}
```

Both estimates hold uniformly in the initially fixed pattern. At least half the completions of each pattern satisfy both requirements for large $`m`$.

For each such word and every $`W\subseteq Z`$ take one successful $`t`$. All resulting sumsets are distinct. The interval $`J`$ recovers the word, which determines $`Z`$, and the restriction to $`Z`$ recovers $`W`$. We have constructed a family $`\mathcal F`$ of size

```math
  |\mathcal F|\ge \tfrac12\,2^{m-L-2}\binom{L}{h}2^h
             \gg \frac{2^m(3/2)^L}{L+1}
             \gg \frac{2^m m^\alpha}{\log m}. \tag{5}
```

Every $`D\in\mathcal F`$ contains $`I`$ and omits both endpoints of $`J`$.

## 3. Affine images and their overlaps

Let $`P=\mathbb Z_p\setminus I`$. It is a cyclic interval of length $`r=m+s+1+2K`$. In particular $`r\lt p/2`$ for large $`p`$. Each member of $`\mathcal F`$ has its missing set contained in $`P`$. Take all translates and nonzero dilations of $`\mathcal F`$. These are still sumsets since

```math
              a+d(A+A)=(a/2+dA)+(a/2+dA).
```

Use one representative $`d`$ from each pair $`\{d,-d\}`$ of nonzero residues. Write $`\mathcal F_{a,d}=a+d\mathcal F`$ for the family after applying this affine map to every member.

**A fixed direction.** For a fixed $`d`$ each output occurs in at most $`O(K)`$ of the families as $`a`$ varies. To see this, scale by $`d^{-1}`$ and use one of its representations to translate back to a member of $`\mathcal F`$. Its missing set contains the endpoints of $`J`$ at separation $`m-1`$. A translate of $`P`$ containing both must contain the intervening short arc, since $`r\lt p/2`$. There are only $`r-m+1=O(K)`$ possible starts of that arc of length $`r`$ containing $`J`$. Consequently

```math
                 \left|\bigcup_a\mathcal F_{a,d}\right|
                      \gg p|\mathcal F|/K. \tag{6}
```

**Distinct directions.** We give the elementary overlap estimate used here, in the spirit of [Green and Ruzsa, Lemma 6](https://people.maths.ox.ac.uk/greenbj/papers/sumsets-sumfreesets.pdf#page=6). After affine normalization let $`P_1`$ have step one and $`P_2`$ have step $`d\not\equiv\pm1`$, both of length $`r`$. Then for large $`p`$

```math
                             |P_1\cap P_2|\le 9r/10 . \tag{7}
```

Indeed suppose $`b=|P_1\setminus P_2|\lt r/10`$. For any positive integer $`j`$,

```math
           |P_1\setminus(P_1+jd)|
               \le 2b+|P_2\setminus(P_2+jd)|\le 2b+j .
```

The left side equals $`\min(r,\|jd\|_p)`$, where $`\|\cdot\|_p`$ is the absolute value of the least absolute residue. With $`j=1`$ we get $`2\le q=\|d\|_p\le 2b+1`$. Take $`j=\lceil r/(2q)\rceil\le r/4+1`$. Then $`r/2\le jq\lt r/2+q\lt r\lt p/2`$, so the left side is at least $`r/2`$ whereas the right side is at most $`2b+r/4+1\lt r/2`$. This proves (7).

A common output for two specified affine maps with distinct chosen directions has its missing set contained in the intersection of their images of $`P`$. There are at most $`2^{9r/10}`$ such outputs. Subtract all pairwise overlaps between directions from the sum of (6). We obtain

```math
        |SS(\mathbb Z_p)|\ge
                 c p^2|\mathcal F|/K-p^4 2^{9r/10}
              \gg \frac{p^{2+\alpha}2^{p/3}}{(\log p)^2},
```

using (5) and $`r=m+O(\log m)`$. Finally $`\alpha>1/3`$ because $`(3/2)^7>16`$. This proves the theorem.
