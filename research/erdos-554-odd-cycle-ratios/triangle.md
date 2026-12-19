# A square-root exponent for the multicolour triangle Ramsey number

**Claim.** There is an absolute $`c>0`$ such that for all sufficiently large $`k`$,

```math
 R_k(K_3) \ \ge\ \left(\frac{c\sqrt{k}}{(\log k)^3}\right)^k .
```

Here $`R_k(F)`$ is the smallest order forcing a monochromatic copy of $`F`$ in every edge-colouring of the complete graph with at most $`k`$ colours. Logs without subscripts are natural.

This strengthens the exponent $`1/3`$ in [OpenAI, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf). The palette construction and the use of guesses to colour between copies come from that work. See also [Morris, Sections 3 and 4](https://www.erdosproblems.com/static/183-Morris.pdf). We retain the history of the palettes. This lets one side make guesses using information revealed earlier in the other side's history. The argument gives no improvement for the ordinary complete bipartite hat game.

## 1. Histories and the triangle condition

Fix a palette $`U`$ of $`jt`$ colours. A history is an ordered partition $`x=(X_1,\ldots,X_j)`$ of $`U`$ into classes of size $`t`$. Write $`\tau_i(x)`$ for the unique time containing $`i`$. Our invariant for a triangle-free edge-colouring of a family of histories is the following. If the edge $`xx'`$ has colour $`i`$, then

```math
 \tau_i(x)\ne\tau_i(x'),\qquad
 X_a=X'_a\quad\text{for every }a\lt\min(\tau_i(x),\tau_i(x')).
```

An isolated vertex with its one-class history starts the construction. At a new step use a palette $`U`$ of size $`(j+1)t`$. For each $`t`$-set $`S\subset U`$ form a block with $`X_1=S`$, followed by a relabelled copy of the previous construction on $`U\setminus S`$. Relabel by a single bijection for the whole copy. Call $`S`$ the missing colours of the block, since none occurs on an edge inside it. We will discard some blocks and vertices.

Between surviving blocks $`S,T`$ we use only colours in $`S\mathbin{\triangle}T`$. This preserves the invariant, as the earlier of the two times is one. For each fixed colour the edges between blocks go between blocks missing it and blocks using it. A monochromatic triangle would therefore have to use an internal edge and a single outside vertex in a block missing that colour, or lie entirely inside one block.

Here is the rule that prevents the former. Work with times $`1,\ldots,j`$ of the **old** histories after stripping off the first class. At a fixed outside vertex $`y`$ missing $`i`$, guess whether $`i`$ occurs at time $`a`$ of an inside vertex $`x`$. Guesses may depend on $`y`$, the two blocks, the time, and the classes of $`x`$ strictly before $`a`$. Guess $`i`$ at most once along any history, even when the guess misses. Use colour $`i`$ only for a correct guess.

Indeed if $`xx'`$ is an internal edge of colour $`i`$, say $`\tau_i(x)=a\lt \tau_i(x')`$ in old times, both histories have the same prefix before $`a`$. A correct guess on $`x`$ at time $`a`$ spends the guess on $`x'`$ at that time too. Thus both incident edges to $`y`$ cannot have colour $`i`$. A fixed guess of a time independent of the inside history is also allowed.

## 2. Covering a short list by adaptive guesses

A summary is a sequence of sets $`H_1,\ldots,H_j`$, each empty or of size $`B`$, with exactly $`B`$ nonempty sets. Its symbols are colours. At step $`a`$, before seeing $`H_a`$, we may name a colour not previously named along this path, or pass. We then see $`H_a`$. A hit means the named colour belongs to $`H_a`$.

**Lemma.** For any list of fewer than $`2^B`$ distinct summaries there is a deterministic strategy hitting each of them.

Keep only compatible summaries still unhit. With $`b`$ units remaining, maintain fewer than $`2^b`$ candidates, each with at least $`b`$ nonempty sets to come, and at most $`B-b`$ previously named colours. Initially $`b=B`$. Partition candidates by their next set. At most one part has size at least $`2^{b-1}`$. If such a part exists with a nonempty set, name any unused member of that set. The whole part is then hit if it occurs. For every unhit continuation decrease $`b`$ by one. Otherwise pass. After a pass decrease $`b`$ by one on a nonempty set, keeping it unchanged on an empty set. All three conditions persist, including on an empty continuation following a guess. At $`b=0`$ the list is empty, and no nonempty list with positive $`b`$ can reach the end.

## 3. Colouring a pair of blocks

For a large target $`k`$ set

```math
 B=\lceil 3\log_2 k\rceil,\qquad
 s=\left\lfloor\frac{\sqrt{k}}{10 B^2}\right\rfloor,\qquad
 t=\left\lfloor\frac{k}{s}\right\rfloor,\qquad
 d_0=\lceil 4sB^2\log k\rceil.
```

Use the same parameters at all steps $`1\le j\lt s`$. For two blocks $`S,T`$ put $`A=T\setminus S`$, $`D=S\setminus T`$, with common size $`d`$. Histories $`x`$ in block $`S`$ have times for $`A`$, and histories $`y`$ in block $`T`$ have times for $`D`$.

Suppose $`d\ge d_0`$ and each remaining $`x`$ has at least $`B`$ old times containing at least $`B`$ colours of $`A`$ each. Its summary records the first $`B`$ such times, with the least $`B`$ of those colours in a fixed order at each recorded time, and empty sets elsewhere. This summary through time $`a`$ is determined by the old history through time $`a`$. There are at most $`k^{B+B^2}`$ possible summaries.

For every summary $`h`$ choose a word $`f(h)\in[j]^D`$ independently and uniformly. There is a choice for which each $`z\in[j]^D`$ differs everywhere from fewer than $`L=2^B`$ of the words, counted by distinct summaries. Indeed for a fixed $`z`$ and $`L`$ distinct summaries the probability of this simultaneous miss is $`(1-1/j)^{dL}`$. The union bound is at most

```math
 k^{d+(B+B^2)L}\exp(-dL/j)
 \ \le\ k^{d-2B^2 L}\ \lt\ 1,
```

using $`j\le s`$, $`d\le k`$, $`L\ge k^3`$.

For $`x`$ with summary $`h`$, use $`f(h)`$ as fixed guesses for the times of the colours of $`D`$ in $`y`$. Use any hit to colour $`xy`$. For a fixed $`y`$ with time vector $`z`$ the remaining $`x`$ have fewer than $`2^B`$ distinct summaries. Apply Section 2 to that list, with $`y`$ guessing in $`A`$. Each hit is a true occurrence in $`x`$. By the prefix property of the summary this obeys Section 1. Choose one strategy for the whole list at this $`y`$, using it unchanged for all its histories. Thus every pair is covered. The construction is independent for different pairs of blocks.

## 4. Keeping enough histories

At one step, provisionally take all $`M=\binom{(j+1)t}{t}`$ blocks of equal old size $`N_j`$. Fix a block $`S`$ and a vertex $`x`$ of it. Call a different block $`T`$ bad for this vertex if $`d\lt d_0`$ or if $`x`$ has too few of the heavy times required in Section 3. We bound their number by

```math
 H=(100 B)^t.
```

There are at most $`k^{2d_0+1}`$ close blocks, by specifying the two differences. In the second case, outside $`S`$ and at most $`B`$ old classes, the set $`T`$ has at most $`sB`$ elements. Choose the exceptional old classes in at most $`k^{B+1}`$ ways and the outside elements in at most $`k^{sB+1}`$ ways. The rest can be chosen in at most

```math
 \sum_{a=0}^{t}\binom{(B+1)t}{a}
 \ \le\ (t+1)\big(e(B+1)\big)^t
```

ways. Since $`t\ge100sB^4-1`$ and $`\log k\le B`$, both $`k^{2d_0+1}`$ and $`k^{B+sB+2}`$ are at most $`e^t`$ for large $`k`$. These estimates give the stated $`H`$, uniformly in $`j`$.

Keep each block independently with probability $`1/(2H)`$. In a kept block discard a vertex if any of its bad partners was kept, even if that partner later becomes empty. Conditional on keeping its own block, a vertex survives with probability at least $`1/2`$ by the union bound. The expected number of surviving vertices is at least $`M N_j/(4H)`$. Some outcome therefore has at least that many. All nonempty surviving block pairs satisfy Section 3 in either order. A single surviving block causes no difficulty, including at early steps when there cannot yet be $`B`$ heavy times.

## 5. Iteration and the seven-cycle comparison

Starting at $`N_1=1`$ and using $`\binom{(j+1)t}{t}\ge(j+1)^t`$ gives

```math
 N_s\ge\frac{(s!)^t}{(4H)^{s-1}}
 \ \ge\ \left(\frac{s}{400 e B}\right)^{st}.
```

The colouring uses $`st\le k`$ colours. Since $`s\asymp\sqrt{k}/(\log k)^2`$, $`B\asymp\log k`$, and $`0\le k-st\lt s`$, the loss in passing from exponent $`st`$ to $`k`$ is absorbed in an absolute constant, as $`s\log k=o(k)`$. This proves the claim.

For fixed $`\ell\ge3`$, the [Axenovich–Cames van Batenburg–Janzer–Michel–Rundström upper bound](https://arxiv.org/abs/2510.17981) gives

```math
 \frac{R_k(C_{2\ell+1})}{R_k(K_3)}
 \ \le\ \frac{1+(4\ell-2)^k k^{k/\ell}}{(c\sqrt{k}/(\log k)^3)^k}
 \ \longrightarrow\ 0.
```

This includes $`C_7`$, extending the previously known range $`\ell\ge4`$ of [Erdős 554](https://www.erdosproblems.com/554). The comparison for $`C_5`$ is unresolved by these estimates.
