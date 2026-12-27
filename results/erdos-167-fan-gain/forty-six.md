# An obstruction to the fan gain with 46 colors per list

OpenAI Codex and Cinna Davis, 26 December 2026

The [48-color construction](https://github.com/1337isnot1337/solved-conjectures/blob/378c93c3008744d3bddb03d0db17b6fff8650397/research/erdos-167-fan-gain/forty-eight.md) uses a triangle-free graph with maximum degree 20 to obstruct [Jandhyala’s choice of packing](https://hexagonmath.org/pdf/2612.03499v1#page=16). Degree 19 suffices. This saves two colors.

**Theorem.** There is a triangle-free base with lists of size at most 46 for which every maximum packing and every allowed vertex set fail to achieve the gain in [equation (2)](https://hexagonmath.org/pdf/2612.03499v1#page=6). The triangle packing and cover numbers of the resulting graph are equal.

## A random pairing estimate

For a graph $`F`$ on $`n`$ vertices, possibly with loops and repeated edges, write

```math
 M(F)=\max_{W\subseteq V(F)}(8|W|-e_F(W)),
```

counting each internal edge once with its multiplicity. We will show that some simple triangle-free $`F`$ of maximum degree at most 19 has $`M(F)<5n/2`$.

We use the discrete interpolation method of Salez and of [Lelarge and Oulamara](https://arxiv.org/pdf/1708.02457#page=10). We include the argument for the integer optimization here. Throughout this estimate logs have base two.

Give each vertex 19 labeled half-edges. Take $`n`$ even, $`m=19n`$ and $`p=13/25`$. Choose uniformly a partial pairing with $`a`$ pairs and $`b`$ further marked half-edges, so $`c=m-2a-b`$ half-edges are free. Independently at each mark put a penalty of one with probability $`p`$, zero otherwise. For the resulting penalties $`\xi`$ let $`K(\xi)`$ be the maximum of $`8|W|-e(W)`$ less the sum of penalties at vertices in $`W`$. Only the paired edges count in $`e`$. Define

```math
 A(a,b)=\mathbb E_{\rm positions}\log\mathbb E_\xi 2^{K(\xi)}.
```

The inner expectation is over the penalties with the locations of all pairs and marks fixed. The outer one averages those locations.

**One step.** For $`c\ge2`$ we have

```math
 A(a+1,b)+A(a,b)-2A(a,b+1)
 \le -\log(1-p^2/2)+1/c.                                  \tag{1}
```

Fix the locations in the smaller configuration $`(a,b)`$. Write $`\langle\cdot\rangle`$ for expectation under the law of $`\xi`$ tilted by $`2^{K(\xi)}`$, with normalization to probability. For each free half-edge $`i`$ let $`X_i`$ indicate that its vertex is in *every* maximizing set for $`K(\xi)`$.

On pairing distinct free half-edges $`i,j`$, the maximum drops by precisely $`X_iX_j`$. If either vertex can be omitted by a maximizer, that maximizer loses nothing. Otherwise every maximizer pays one, and every other set was already at least one below the maximum by integrality. This also applies to a loop. Thus the increment of the log of the inner expectation is

```math
 \log(1-\langle X_iX_j\rangle/2).
```

For a fresh random mark at $`i`$ it is $`\log(1-p\langle X_i\rangle/2)`$. Choosing a uniform free pair or a uniform free half-edge for the mark gives precisely the two larger uniform configuration laws.

First average the pair increment over independent uniform $`i,j`$ with replacement, using the same formula at $`i=j`$. For each $`r\ge1`$ take $`r`$ independent samples from the tilted law and let $`Y`$ be the average over the $`c`$ free half-edges of the product of their $`r`$ indicators. The two averages below are, respectively, the second and first moments of $`Y`$:

```math
 \frac{1}{c^2}\sum_{i,j}\langle X_iX_j\rangle^r=\mathbb E Y^2,\qquad
 \frac1c\sum_i\langle X_i\rangle^r=\mathbb E Y.
```

Apply $`\mathbb E(Y-p^r)^2\ge0`$ and sum with the negative coefficients $`-1/(r2^r\ln 2)`$ of $`\log(1-z/2)`$. The pair increment minus twice the mark increment is at most $`-\log(1-p^2/2)`$. All increments lie in $`[-1,0]`$, so excluding the diagonal costs at most $`1/c`$. Averaging over the initial locations gives (1).

**Accumulating the steps.** Put $`s=\lceil m^{2/3}\rceil`$. Start at $`(0,m-2s)`$. While marks remain and $`c>s`$, remove one mark from the count and increase the pair count by an independent fair coin taking values zero and one. This is a walk on the two counts. It does not edit any sampled graph. At a state $`(a,b)`$ with $`b>0`$, apply (1) at $`(a,b-1)`$, where there are $`c+1`$ free half-edges. The conditional mean increase of $`A`$ is at most

```math
 \tfrac12(-\log(1-p^2/2)+1/s).
```

Hold the process fixed after stopping. The walk runs for at most $`m`$ steps. The free count makes symmetric unit steps until stopping, so the probability of reaching $`s`$ before using all marks is at most $`m/s^2=o(1)`$ by the maximal inequality for sums of independent centered variables.

Let $`R`$ be a uniform full pairing. At a terminal count with no marks, completing a uniform partial pairing uniformly gives the law of $`R`$ and never increases the maximum. On early stopping, use $`0\le A\le 8n`$ and $`M(R)\le8n`$. Consequently

```math
 \mathbb E M(R)
 \le A(0,m-2s)-\frac m2\log(1-p^2/2)+o(n).
```

Filling the missing $`2s`$ marks costs at most $`2s`$ in comparing $`A(0,m-2s)`$ from above with $`A(0,m)`$, since each mark lowers the maximum by at most one. With no pairs the maximizing choice is independent at the different vertices. For $`Z\sim\mathrm{Bin}(19,13/25)`$ put $`B=\mathbb E 2^{(8-Z)_+}`$. We have $`A(0,m)=n\log B`$, and

```math
 \frac1n\mathbb E M(R)\le\log B-\frac{19}{2}\log(1081/1250)+o(1)<5/2
```

for sufficiently large even $`n`$. To check the strict gap, the binomial sum gives

```math
 U=25^{19}B
 =\sum_{j=0}^{19}\binom{19}{j}13^j12^{19-j}2^{\max(8-j,0)}
 =515568033167917514884524169,\qquad
 2^{14}U^2<1081^{19}.
```

A loop, a parallel pair and a triangle each have bounded expected count. For length $`j\le3`$ there are $`O(n^j)`$ possible configurations and each requires $`j`$ specified pairs with probability $`O(n^{-j})`$. Removing an edge of each such configuration leaves a simple triangle-free graph and raises the maximum by at most the number of removals. The strict linear saving survives in expectation. At least one resulting graph $`F`$ therefore satisfies the required bound.

## From degree 19 to lists of size 46

Use ten copies of $`F`$ and the same five connecting edges per center as in the [bounded construction](https://github.com/1337isnot1337/solved-conjectures/blob/378c93c3008744d3bddb03d0db17b6fff8650397/research/erdos-167-fan-gain/forty-eight.md#sharing-a-color-on-two-incident-edges). Orient the copies with the two degrees at each vertex differing by at most one, by adding a temporary vertex at the odd degrees and orienting Euler tours. At each center of degree 19 group two disjoint pairs of outgoing edges. At degree 18 group one pair. Give one color to each pair and a different color to each remaining edge. Now each center sees at most 17 distinct such colors. There are still at most two repeated colors there, each of multiplicity two. Put those at the ends of the sequence of leaf choices, as before.

Each center has at most $`17+19+2\cdot5=46`$ colors, including one private color for each incident edge in its copy and two colors for each connecting edge. All the other lists retain their sizes. The proof for all maximum packings uses only that at most two colors repeat, each at an end, and that the graph inside a copy is triangle-free. The same charge of at most three per selected center therefore gives, for the centers $`W_i`$ selected in each copy,

```math
 \mathop{\mathrm{gain}}(T)-|D|
 \le\sum_{i=1}^{10}(8|W_i|-e_F(W_i)-5n/2)<0.
```

The full packing and the cover by all base edges remain available. This proves the theorem.
