# A lower bound for expansions with periodic stretches

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3339)

The [construction](https://github.com/1337isnot1337/solved-conjectures/blob/18b4ac8f90e51fa113434c229152b5e16561df6b/research/queffelec-continued-fraction-normal/README.md) gives continued fraction normal numbers with linear base-$`b`$ complexity and arbitrarily long zero runs. Here we give an obstruction for any fixed repeating pattern. We use a two-sided theorem of Ormes and Pavlov and then treat the one-sided case left by that theorem.

**Theorem.** Let $`x`$ be continued fraction normal, and let $`b\ge2`$ be an integer. If some nonempty word occurs to arbitrarily high powers in the base-$`b`$ expansion of $`x`$, then

```math
 \limsup_{n\to\infty}\left(p_b(n,x)-\tfrac32 n\right)=+\infty .
 \tag{1}
```

In particular (1) holds if the nonzero digits have lower density zero. Indeed in that case there are arbitrarily long zero runs.

**Corollary.** If a continued fraction normal number satisfies $`p_b(n,x)\le3n/2+O(1)`$, then the two-sided sequences all of whose blocks occur arbitrarily far out in this base expansion form a single aperiodic minimal subshift. In particular each block that occurs infinitely often has bounded gaps between its occurrences.

The estimate (1) leaves a gap between the lower slope $`3/2`$ and the constructed upper slope 2. We do not assert that the base expansion itself must be recurrent from its first digit.

## 1. A word lemma

Let $`z=z_1z_2\cdots`$ be a one-sided word over a finite alphabet with a distinguished symbol 0. Suppose it has infinitely many nonzero symbols and arbitrarily long zero runs, and its block count satisfies

```math
 p_z(n)\le\tfrac32 n+C .
 \tag{2}
```

We claim that, up to a finite initial part, $`z`$ consists of copies of a single word $`W`$ separated by zeros. The first and last letters of $`W`$ are nonzero. Moreover if $`m_i`$ are the successive positions of the **ends** of those copies, then

```math
 m_{i+1}-2m_i\longrightarrow+\infty.
 \tag{3}
```

**Limits at the ends of gaps.** Call the distance between two consecutive nonzero positions a gap. After gaps tending to infinity choose a subsequential limit $`Y`$ of the right-infinite words starting at the second nonzero position. This means agreement on each fixed finite prefix eventually. Such a limit exists by compactness and starts with a nonzero symbol. It is unique. Indeed for each $`n`$ it supplies $`n`$ words consisting of $`n-i`$ leading zeros and the first $`i`$ symbols of $`Y`$, for $`1\le i\le n`$. These are distinct by the position of the first nonzero symbol, and a second limit differing by its $`k`$th symbol would supply at least $`n-k+1`$ additional words for $`n\ge k`$, contradicting (2).

Choose also a limit $`Z`$ looking backwards from the first nonzero position of gaps tending to infinity. These positions tend to infinity, so there is no issue at the start of the word. This limit supplies $`n`$ words ending in zeros, formed by reversing the prefixes of $`Z`$ of lengths $`1,\ldots,n`$ and padding them on the right to length $`n`$.

By [Ormes and Pavlov, Theorem 1.2](https://cs.du.edu/~rpavlov/NORPnonminimal.pdf#page=2), a two-sided sequence satisfying (2) either is uniformly recurrent or is eventually periodic in both directions. Apply this first to the bi-infinite sequence having zeros to the left and $`Y`$ on the right. All its blocks occur in $`z`$. It cannot be uniformly recurrent since its initial nonzero symbol of $`Y`$ has arbitrarily long gaps of absence on the left. Thus $`Y`$ is eventually periodic. The same reasoning, with reversal, applies to $`Z`$.

In fact $`Y`$ is eventually zero. Otherwise the trailing zero runs of its prefixes have bounded length $`K`$ by eventual periodicity. In the second family of $`n`$ words above, at most $`K+1`$ have at most $`K`$ trailing zeros, since $`Z`$ begins with a nonzero symbol. The two families would give at least $`2n-K-1`$ blocks, contradicting (2). Write $`Y=W000\cdots`$, with $`W`$ ending in its last nonzero symbol, and put $`l=|W|`$.

**Forcing successive copies.** By uniqueness of the limit, after every sufficiently large gap $`g`$ the word begins with $`W`$, starting at the second endpoint. Otherwise the exceptions would yield a different limit. Let $`h`$ denote the gap from the end of this copy to the next nonzero symbol. As $`g\to\infty`$, necessarily $`h\to\infty`$ by the same uniqueness.

For $`n=g+l+h-1`$ there are $`g`$ different length-$`n`$ blocks with $`0,\ldots,g-1`$ leading zeros followed by $`W`$ and containing the next nonzero symbol as well. There are also $`n-l+1`$ blocks with just $`W`$ and zero padding, from the limit $`Y`$. These two groups are disjoint by the number of nonzero symbols.

We can add any fixed number $`D`$ of further blocks once $`g`$ is sufficiently large. Fix $`D`$ earlier occurrences from the preceding argument whose following gaps $`h'`$ are distinct, possible since the following gaps are unbounded. Start a block at each of those copies of $`W`$. Eventually all those $`h'`$ are less than $`h`$ and the next nonzero symbol after each copy is visible. Their locations distinguish the new blocks from one another and from the preceding two groups. Hence

```math
 n-l+1+g+D\le\tfrac32 n+C,\qquad
 h-g\ge2D-2C-3(l-1).
```

Since $`D`$ is arbitrary, $`h-g\to+\infty`$ as $`g\to\infty`$. Start after any sufficiently large gap. Every next gap following the indicated copy is larger, and hence starts the same procedure again. This proves the asserted form of the tail.

**Counting all preceding gaps.** Index its copies by $`0,1,\ldots`$ and put

```math
 g_i=m_i-l+1-m_{i-1}\quad(i\ge1),\qquad
 n_j=g_j+l+g_{j+1}-1=m_{j+1}-m_{j-1}-l+1.
```

The $`g_i`$ are strictly increasing. For every $`1\le i\le j`$ use the $`g_i`$ starting positions for the $`i`$th copy as above, now taking blocks of length $`n_j`$. Each still contains the first nonzero symbol after that copy. Its leading zeros identify the offset, and the location of the next nonzero after $`W`$ identifies $`i`$ since the $`g_{i+1}`$ are distinct. Adding the isolated copies of $`W`$ gives

```math
 n_j-l+1+\sum_{i=1}^j g_i\le\tfrac32 n_j+C .
```

Here $`\sum_{i=1}^j g_i=m_j-m_0-j(l-1)`$. Substitution gives $`m_{j+1}-2m_j\ge m_{j-1}-O(j)`$. Since the gaps are increasing positive integers, $`m_{j-1}`$ grows at least quadratically. This proves (3).

## 2. From periodic stretches to folding

Write $`x=\lfloor x\rfloor+\sum_{i\ge1}d_i b^{-i}`$. Suppose (1) fails, so $`p_b(n,x)\le 3n/2+C_0`$. If there are arbitrarily high powers of a word of length $`t`$, then

```math
 z_i=d_{i+t}-d_i
```

has arbitrarily long zero runs. It has infinitely many nonzero entries since $`x`$ is irrational. Also $`p_z(n)\le p_b(n+t,x)`$, giving (2). The word lemma applies to this signed alphabet.

The integer $`c=\sum_{a=1}^l W_a b^{l-a}`$ is nonzero. The nonzero leading digit dominates the absolute value of the remainder since $`|W_a|\le b-1`$. Summing the differences gives

```math
 (b^t-1)\{x\}-\sum_{a=1}^t d_a b^{t-a}
 =\sum_{i\ge1}z_i b^{-i}
 =R+c\sum_{i\ge i_0} b^{-m_i}
```

with a rational $`R`$, for any sufficiently late $`i_0`$. Thus $`y=\sum_{i\ge i_0} b^{-m_i}`$ is a rational affine function of $`x`$ with nonzero slope. By [Vandehey, Theorem 1.1](https://arxiv.org/pdf/1504.05121#page=3), it too must be continued fraction normal.

For completeness we give the [folding](https://web.williams.edu/Mathematics/sjmiller/public_html/book/papers/vdp/PoortenShallit_FoldedContFrac.pdf) argument that precludes this. Take $`i_0`$ with $`m_{i_0}\ge2`$ and $`m_{i+1}-2m_i\ge2`$ for all $`i\ge i_0`$. The first partial sum has even continued fraction word $`[0;a_1,1]`$ with $`a_1=b^{m_{i_0}}-1`$. If the current partial sum has even word $`[0;a_1,\ldots,a_L]`$ and denominator $`Q=b^{m_i}`$, the next step adds $`1/(ZQ^2)`$ with $`Z=b^{m_{i+1}-2m_i}`$. By the convergent formula the appended complete quotient is

```math
 Z-[0;a_L,\ldots,a_1]=[Z-1;1,a_L-1,a_{L-1},\ldots,a_1].
```

At the first step the zero in this expression is removed by merging its two neighbors, giving the appended word $`Z-1,1+a_1`$. The length remains even. Thereafter the old last letter is first $`1+a_1`$ and then always $`a_1`$, so no further zero occurs. All partial quotients in the nested words, hence in $`y`$, belong to

```math
 \{1,\ldots,1+a_1\}\ \cup\ \{b^k-1:k\ge1\}.
```

This omits infinitely many positive integers, contradicting normality. This proves the theorem.

## 3. The two-sided limit

Let $`X`$ consist of the two-sided sequences all of whose blocks occur arbitrarily far out in the digit expansion. Equivalently, take limits of windows centered at positions going to infinity. This gives a nonempty closed shift-invariant set. By the theorem, under the corollary's hypothesis $`X`$ contains no periodic point. Hence it contains no point eventually periodic in either direction, since shifting out along a periodic tail would give a periodic limit.

By Ormes and Pavlov every point of $`X`$ is uniformly recurrent, so its orbit closure is minimal. Two distinct minimal orbit closures would be disjoint. For all large $`n`$ they could then have no common block of length $`n`$, since common blocks of unbounded length could be centered and a common limit extracted. Each has at least $`n+1`$ blocks by Morse–Hedlund, contrary to the bound on $`p_b(n,x)`$. Thus $`X`$ is a single minimal subshift. If a block occurred infinitely often with unbounded gaps in the original expansion, centering windows in those gaps would give a point of $`X`$ omitting that block, whereas some other point of $`X`$ contains it. Minimality rules this out.
