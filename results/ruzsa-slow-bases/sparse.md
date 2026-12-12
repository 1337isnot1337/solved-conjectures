# Few pairs in a short interval after the shifts

Use the [large auxiliary powers](guards.md). This is the main new estimate. Before the Bernoulli step, call $`x`$ a match if $`x`$ and $`n-x`$ pass all the low tests for stages $`k,j`$, respectively. We only need targets $`0\le n\le16X`$ and $`0\le x\le8X_k`$. No physical lower cutoff is required here.

**Claim.** One can arrange the mask data and shifts, on a tail of stages, to have both properties below. Take $`C_0=10^6`$.

- If $`h/10\le t=j-k\le C_0 B_0`$, every interval of length $`L_1 2^{t/8}`$ in the stated range contains at most $`2^{O_\alpha(z)}`$ matches. Moreover at most $`O(d^2)`$ pairs of shift indices occur there, counting the **actual tuple** supplying all the shifts of a side as one index.
- For all stages with $`t\gt C_0 B_0`$ together, fewer than $`\lceil d\rceil`$ distinct earlier summands can give matches at a fixed target.

We first choose rotations and matrices independently of the shift tables, requiring suitable estimates simultaneously. All random existence arguments below have summable failure probabilities.

## 1. Rank estimates with a shift held fixed

Use the decomposition $`L_i=W_i GQ`$ from [Part 3](guards.md) for $`b_G/8\le t\le C_0 B_0`$, where $`b_G=\log G`$. Ignore the tests at $`Q`$. Impose the ordinary tests at both $`W_i`$. Additionally we may impose the tests at $`G`$ on **one** side with any prescribed constant cyclic shifts. Let $`P=1`$ without these additional tests and $`P=G`$ with them. In every interval of length $`Y`$ the number passing is at most

```math
 2^{O_\alpha(z d^{0.49})}
 \left(1+\frac{2^{z d^{0.53}}Y}{\sqrt{W_1 W_2 P}}\right).
 \tag{1}
```

We also use (1) with only the two main prime systems and their rows at the two stages, $`P=1`$, when $`t\gt C_0B_0`$ and $`k\ge j/3`$. There $`W_i`$ denotes just that main part. With only the later main system take $`W_1=1`$.

Here are the details of the adaptation of [the interval estimate](ranks.md). Each prime at each stage tested is one component. All the component matrices used together have the required independence. In the first range, an ordinary power on both sides cannot have passed through a hold in between, since this would take $`\gg j`$ steps. The held matrices in $`G`$ are used on at most one side and are independent of all ordinary components. For the distant range we use no guard matrices or growing or shrinking guard primes. This avoids any requirement of independence across the hold.

Write $`l=\lceil d^{0.49}\rceil`$, $`b=z d^{0.53}`$ and take intervals of length $`Y_0=2^{-b}\sqrt{W_1W_2P}`$. Fix the rows by taking a largest class. If there are $`m`$ components, freeze one whenever a subspace of dimension below $`l`$ contains at least $`1/(m+1)`$ of its current horizontal vectors, projected off any exceptional coordinate. Pass to this part and fix a full residue in a largest class. This costs a factor at most $`(m+1)p^{l+1}S_i`$ for that component, since the shift is prescribed. With more than $`2^{C_\alpha z l}`$ original matches, for sufficiently large $`C_\alpha`$, there remain more than $`l+1`$ distinct ones after all such steps. Greedy choice now gives $`l`$ matches with independent projected vectors in every remaining component, since the union of the current spans cannot cover the set.

The frozen modulus, the least common multiple of frozen powers, is at least the square root of their product since each prime occurs at most twice. It cannot exceed $`Y_0`$ since two points remain. Thus not all components are frozen. Candidate tuples for given frozen data number at most

```math
 \left(2^{-b} j^{O(1)}
          \prod_{\text{remaining }c}p_c^{a_c}\right)^l.
```

The cost in probability is at most $`(S_i p_c^{-a_c+1})^l`$ in each remaining component by the independent uniform matrix rows. The independence test involves no matrix entries, since we fixed the residues to test, including their cyclic shifts before digit extraction. As in the original proof we enumerate all frozen values and discard their tests. Summing also over stage pairs, integer intervals, rows, targets and **all** choices of constant shifts, the bound is $`2^{O_\alpha(j)+(-b+O_\alpha(z))l}`$. This is summable as $`bl\ge j d^{0.02}`$. Subdivision proves (1).

## 2. Arithmetic progressions in a live product

Fix a stage and row, before the cyclic shifts. In the product $`G`$ let $`E`$ be the accepted set at that row, as a subset of the cyclic group. Then $`|E|\le D\sqrt G`$. For any arithmetic progression of $`M'`$ terms with step a unit modulo $`G`$, counting repeated terms, and any translate of $`E`$, we have

```math
 \frac{\#\{\text{terms in that translate}\}}{\sqrt G}
 \ \le\ D\,\frac{M'}G+G^{-1/4+o(1)} .
 \tag{2}
```

No assumption about the matrices is needed for this inequality.

First consider a single factor $`P'=p^{2a}`$, and put $`q=p^a`$. Each label gives a translated graph in the digit vectors over $`\mathbb F_p`$, with one group over $`\mathbb F_q`$. At a nontrivial additive character of the vector space its sum has absolute value at most $`\sqrt q+1`$. Indeed a nonzero vertical functional is a nonzero trace functional on the extension field, so the quadratic part is a nontrivial character applied to a nonzero multiple of the square. The complete sum has magnitude $`\sqrt q`$ by differencing in $`x`$ and using character orthogonality in every nonzero difference. With only a horizontal frequency the complete sum vanishes. Deleting the origin costs at most one.

A nontrivial cyclic character factors in the $`2a`$ digits as complex exponentials with real frequencies. Expand each in the additive characters of $`\mathbb F_p`$. For a frequency $`u`$ the normalized coefficient at $`v`$ has absolute value at most $`\min(1,1/(2p\|u-v/p\|))`$ by a geometric sum, with value one allowed at distance zero. The sum of absolute values is $`O(\log p)`$. At least one digit is already a pure nonzero field frequency, as is seen by removing the exact power of $`p`$ in the cyclic frequency. Hence no constant vector character occurs. The cyclic sum on the factor is bounded by

```math
 s_p(\sqrt q+1)(C\log p)^{2a}
   \le (P')^{1/4+o(1)} .
```

Use the Chinese remainder theorem and group nonzero frequencies according to the product $`F`$ of the factors on which they are nontrivial. The character sum divided by $`\sqrt G`$ is at most $`G^{o(1)}F^{-1/4}`$. Such frequencies are among the nonzero multiples of $`G/F`$. Multiplication by the progression step permutes those multiples. The sum over them of the absolute progression sums is at most $`O(F\log(2F))`$ by the geometric sum bound. Fourier inversion therefore gives error at most

```math
 G^{-1+o(1)}\sum_{F\ne1} F^{3/4}\log(2F)
 \le G^{-1/4+o(1)}
```

since the number of factors is bounded. The zero frequency gives the first term in (2). This use of the frequency spacing is important when the product has many factors.

## 3. A graph of shift choices

Now let $`h/10\le t\le C_0 B_0`$. Fix a target and an interval $`I`$ of length at most $`L_1 2^{t/8}`$ in $`[0,8X_k]`$. First reveal any shifts at $`Q`$, keeping all shifts in $`G`$ independent and unrevealed. The tests other than $`G`$ and the two shift indices at each $`x`$ are now known. Form a bipartite graph with one vertex per shift index on each side. Each vertex carries an independent uniform element of $`\mathbb Z/G\mathbb Z`$ by the Chinese remainder theorem. Join an index pair when some $`x\in I`$ with those indices passes all tests, including $`G`$. We bound the following two sums by $`2^{-c_\alpha t}`$ for a positive constant $`c_\alpha`$.

1. The sum of the probabilities of the edges.
2. At each vertex, conditional on **any value** of its shift, the sum over incident edges of their conditional probabilities.

For both bounds we may add over individual $`x`$ rather than merging witnesses.

**First range, $`t\le b_G/8`$.** Put $`U=L_2/\gcd(L_1,L_2)`$ and $`V=L_1/\gcd(L_1,L_2)`$. They are also the ratios for the systems outside $`G`$. The [common equations](fields.md) give at most $`j^{O(1)}D\sqrt{UV}`$ compatible pairs of low residues outside $`G`$. Indeed we can prescribe rows, labels, carries and the extra horizontal digits on longer sides, then solve the common equations and recover the extra vertical digits. At $`Q`$ both exponents agree, and the shifts if used are already determined by the ordinary solutions. For each such pair the possible $`x`$ in $`I`$ form a progression of at most

```math
 1+ \frac{G 2^{t/8}}{U}
```

terms with step $`L_1 U/G`$, a unit modulo $`G`$. Without conditioning the probability per term is at most $`D/G`$. Given one shift, the number passing on that side is bounded by (2), applied to the progression or its reflection, and the probability for the other side is at most $`D/\sqrt G`$. Thus both sums are bounded by

```math
 j^{O(1)}D\sqrt{UV}\left(2^{t/8}/U+G^{-1/4+o(1)}\right).
```

By [the variation estimates](guards.md), $`\log(U/V)=t+O_\alpha(z)`$ and $`\log V\le t/100`$ eventually, as $`t\ge h/10\gg z`$ with ratio tending to infinity. Hence the first term has exponent $`-3t/8+o(t)`$ and the second exponent at most $`-t`$ eventually.

**Second range, $`t\ge b_G/8`$.** Use (1) on the whole earlier physical range, discarding $`Q`$. Without conditioning take $`P=1`$ and pay $`D/G`$ per candidate. At a fixed vertex with prescribed shift take $`P=G`$ on its side and pay $`D/\sqrt G`$ on the other. Dropping the restriction to that index when bounding the number of candidates is valid, since (1) tests the same prescribed shift at all integers. Using $`W_i=L_i/(GQ)`$ bounds both sums by

```math
 2^{o(B_0)}\left(G^{-1/2}+Q\sqrt{H_1H_2}\,2^{-t/2}\right).
```

Here $`\log Q\le b_G/500`$, $`h=o(B_0)`$ and $`b_G\asymp_\alpha t`$ in this second range. This proves both assertions.

## 4. Simultaneous sparsity

On a matching the edge events are independent. At a fixed vertex its incident edge events are independent given the shift there. The preceding two bounds thus give probability at most $`2^{-c_\alpha t l'}`$ for a matching of size $`l'=\lceil d\rceil`$, or for a star of that size about a specified vertex. Use a union bound for all centers, stages, targets and intervals with integer endpoints, in all $`2^{O_\alpha(j)}`$ choices. Since $`td\ge hd/10`$ and $`hd/j\to\infty`$, this is summable. The conditioning at $`Q`$ may be removed before this union bound, separately for each stage pair.

A maximal matching now meets every edge in an endpoint and the maximum degree is less than $`l'`$. Thus there are at most $`2(l')^2`$ index pairs. Fix one. Guess the rows and the omitted last ordinary pairs. This costs $`2^{O_\alpha(z)}`$ since the number of primes is bounded. It fixes the ordinary residues in $`W_i`$. The common equations at $`Q`$ and $`G`$ give at most $`D`$ pairs of further residues, guessing all carries and labels, since the shifts are fixed. For any full low pair there is at most one $`x`$ in $`I`$ on a tail, as its step is $`L_1 U`$ with $`\log U\ge t-O_\alpha(z)`$. This proves the first part of the claim. The use of integer endpoints is harmless since the unique integer members of any interval can be specified by the first and last integers in it.

## 5. The distant past

The product $`W_i`$ of just the main primes with their row, ignoring all additional powers, has

```math
 \log W_i \ge i'-h_{i'}- 2\cdot10^4 B_0(i')
```

at stage $`i'`$ by the sizes and number of the powers. For $`k\ge j/3`$ with $`t\gt C_0B_0`$, apply (1) with $`P=1`$ on $`[0,8X_k]`$. The indexed quantities $`h_{i'},B_0(i')`$ are eventually increasing, so the second term in parentheses is $`o(1)`$. For all $`k\lt j/3`$ together apply the one-test version on $`[0,8\cdot2^{j/3}]`$. For each fixed $`n`$ this gives at most $`2^{o(B_0)}`$ distinct candidates for $`x`$ in all.

The partners $`n-x`$ have distinct shift indices at stage $`j`$. Indeed the two main primes alone after dropping the possibly omitted last pairs suffice. The argument of [Part 2 of the interval estimate](ranks.md) applies to their prefixes unchanged, since this reduces their log modulus by only $`O_\alpha(z)`$. The partner interval has length at most $`8X2^{-C_0B_0}`$, smaller than the truncated main modulus times $`2^{-h}`$. Its required injectivity may be imposed in the original choice of rotations, since that estimate has summable failures.

At stage $`j`$ all live tests together have success probability at most $`2^{-\Omega(B_0)}`$ per candidate, independently across the distinct indices. The candidate list used no shifts anywhere. The probability of at least $`\lceil d\rceil`$ successes for any target is at most $`2^{O(j)-\Omega(d B_0)}`$, which is summable. This argument and Part 4 use the same random tables, by the union bound. This finishes the proof of the claim.
