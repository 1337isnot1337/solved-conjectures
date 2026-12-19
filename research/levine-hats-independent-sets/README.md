# Levine's hat game with a common group sum

The [large-message estimate](fibres.md) gives a second route to vanishing success. It allows arbitrary message sizes when few messages lead to the same output for a fixed context. It also covers small average conditional entropy of the message given the output.

[Research issue #1452](https://github.com/1337isnot1337/solved-conjectures/issues/1452) · [Scope and literature](SOURCES.md) · [Finite checks](verify.py)

Separate bounds cover [limited observations and short stacks](observations.md) and [positive clause certificates](monotone-certificates.md). The [graph sampling conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/afkk-random-induced-subgraphs/README.md) have a separate counterexample.

**Partial theorem, 11 December 2026.** The [Levine conjecture](https://arxiv.org/pdf/2208.06858v2#page=1) asks whether the probability that all players pick black hats tends to zero. Here is a proof for a class of strategies in which each player uses the sum of labels on the other stacks. The group, the labels and the decoders may all change as the number of players grows.

## Statement

There are $`t`$ independent rows. In row $`i`$ the vector $`X_i`$ consists of independent fair bits, with 1 denoting black. The row also contains a label $`Z_i`$ in a common finite abelian group $`G`$. A label can depend arbitrarily on its own stack, with optional private randomness independent across rows. A decoder $`c_i`$ chooses an index using only

```math
s_i=\sum_{\ell\ne i}Z_\ell.
```

Let $`P`$ be the probability that $`X_{i,c_i(s_i)}=1`$ for all $`i`$. The stack sizes are unrestricted. Only finitely many bits per row can be queried by a decoder on a finite group.

**Theorem.** Suppose $`B\ge1`$ is fixed and every label satisfies $`\Pr(Z_i=z)\le B/|G|`$ for all $`z`$. Then $`P=o_B(1)`$ as $`t\to\infty`$, uniformly over the remaining parameters. If, in addition, $`\Pr(Z_i=z)\ge b/|G|`$ for a fixed $`b>0`$, then

```math
P=O_{b,B}\left(\frac{(\log\log t)^2}{\log t}\right).
```

This includes uniform labels. Even with uniform labels the order cannot be smaller than $`1/\log t`$. For instance, use a group of $`q`$ residues, choose the label of each row uniformly among its black positions in the first $`q`$ hats, and use a uniform fallback if they are all white. Guess the negative of the other labels' sum. Conditional on no fallback, the labels are still independent and uniform. Thus

```math
P\ge \frac{(1-2^{-q})^t}{q}.
```

Taking $`q=\lceil\log_2 t+2\log_2\log_2(t+2)\rceil`$ gives $`P\ge(1-o(1))/\log_2 t`$. The random tie breaker can be implemented by unused hats on an infinite stack. On finite stacks one may take $`q`$ a power of two at least $`2\log_2(t+2)`$ and use a uniform cyclic starting point, taking the first black position in cyclic order. This gives the same order with exact uniformity.

The density hypothesis has real content. With arbitrary labels one can take a direct product with a separate coordinate for each player and encode the entire finite row in that coordinate. The sum seen by a player then reveals all other rows. Such an encoding can have arbitrarily high density relative to uniform measure.

## Reduction to one row

Write $`T=\sum_i Z_i`$. For each $`u\in G`$ let

```math
p_i(u)=\Pr\{X_{i,c_i(u-Z_i)}=1\},
```

where the probability uses the original marginal of row $`i`$. Fix $`u`$ and expose the first $`t-1`$ rows. For the total to equal $`u`$ the last row must have a specified label, an event of probability at most $`B/|G|`$. The first $`t-1`$ tests with this specified total are independent. Disregarding the last test gives

```math
P\le B\,\mathbb E_{u\in G}\prod_{i\lt t}p_i(u).
```

All unqualified averages on finite sets are uniform. If $`P>0`$, the set $`R`$ on which this product is at least $`P/(2B)`$ has density $`a=|R|/|G|\ge P/(2B)`$. On $`R`$ the sum of $`1-p_i(u)`$ for $`i\lt t`$ is at most $`\ln(2B/P)`$. In particular some row has

```math
\varepsilon=\mathbb E_{u\in R}(1-p_i(u))\le\frac{\ln(2B/P)}{t-1}.
```

We will bound this average error away from zero for fixed positive $`a`$ and bounded $`B`$. The key is to limit how many different hats can be predicted reliably on cells of a given size.

## A bound on the number of predictable hats

Suppress the row index. Put $`N=|G|`$, let $`U`$ be uniform on $`R`$ independently of the row, and put $`S=U-Z`$. For each nonempty decoder cell $`C_j=c^{-1}(j)`$ define

```math
w_j=|C_j|/N,\qquad
r_j=\frac{\Pr(S\in C_j)}{w_j},\qquad
e_j=\frac{\Pr(S\in C_j,\ X_j=0)}{w_j}.
```

Thus $`\sum_j w_j e_j=\varepsilon`$ and $`\sum_j w_j=1`$. When the lower density bound holds we have $`r_j\ge b`$ for every cell.

**Lemma.** For $`0<d,\delta\le1`$ let $`J`$ consist of the labels satisfying $`w_j\ge\delta`$, $`r_j\ge d`$ and $`e_j\le d/4`$. Then

```math
|J|\le \frac{32B}{ad^2}\left(1+k\log_2(1/\delta)\right),\qquad
k=\left\lceil\frac{512B^2}{d^2}\ln\frac{256B}{ad}\right\rceil .
```

**Proof.** We may assume $`m=|J|>0`$. Define

```math
f_j(z)=N\,\mathbb E[(2X_j-1){\bf1}_{Z=z}],\qquad
F(u)=\mathbb E_{j\in J}\mathbb E_{s\in C_j} f_j(u-s).
```

Each $`f_j`$ takes values in $`[-B,B]`$. For fixed $`j`$, averaging $`f_j(u-s)`$ over $`u\in R`$ and $`s\in C_j`$ gives $`r_j-2e_j`$. Hence $`\mathbb E_R F\ge d/2`$.

### Finding common shifts

We use a sampling argument in the style of [Croot and Sisask](https://arxiv.org/abs/1003.2978). Draw $`k`$ independent pairs by first choosing $`j`$ uniformly from $`J`$ and then $`s`$ uniformly from $`C_j`$. Form the sample mean

```math
L(u)=k^{-1}\sum_{\ell=1}^k f_{j_\ell}(u-s_\ell).
```

For any fixed $`u`$, Hoeffding's inequality gives

```math
\Pr(|L(u)-F(u)|>d/16)
 \le 2\exp(-kd^2/(512B^2))\le ad/(128B).
```

Averaging over $`u`$ and using Markov's inequality, at least three quarters of samples have error at most $`d/16`$ outside an exceptional set of uniform measure at most $`ad/(32B)`$. Call these samples good.

Fix a tuple of labels for which at least half the shift tuples in $`\prod_\ell C_{j_\ell}`$ are good. These give at least $`\delta^k N^k/2`$ tuples. There are only $`N^{k-1}`$ possible vectors of differences $`(s_2-s_1,\ldots,s_k-s_1)`$. In a largest class, fix one good tuple and write the others, including itself, as its translates by $`h\in D`$. In particular

```math
|D|\ge \delta^k N/2.
```

The sample mean for the translated tuple at $`u+h`$ equals the original mean at $`u`$. Thus for each $`h\in D`$, the difference $`|F(u+h)-F(u)|`$ is at most $`d/8`$ except on a set of uniform measure at most $`ad/(16B)`$. Within $`R`$ that set has relative measure at most $`d/(16B)`$. Since the difference never exceeds $`2B`$, we obtain

```math
\mathbb E_{u\in R} F(u+h)\ge d/2-d/8-2B\cdot d/(16B)=d/4.
```

### How much a noisy label can reveal

Take $`H`$ uniform on $`D`$ independently of the row and set $`Y=Z-H`$. Averaging the last inequality over $`H`$ replaces each $`f_j`$ by

```math
g_j(y)=\mathbb E_H f_j(y+H)
=N\,\mathbb E[(2X_j-1){\bf1}_{Y=y}].
```

Therefore $`\mathbb E_{j\in J,s\in C_j,u\in R}g_j(u-s)\ge d/4`$, with the nested averages used above. Squaring, then enlarging the average over $`R`$ of the nonnegative squares to the whole group at cost $`1/a`$, gives

```math
\sum_{j\in J}\mathbb E_{y\in G}g_j(y)^2\ge ma d^2/16.
```

Let $`q(y)=N\Pr(Y=y)\le B`$. Then $`g_j(y)=q(y)\mathbb E[2X_j-1\mid Y=y]`$ on the support. With information in bits, the binary entropy inequality $`1-h_2((1+x)/2)\ge x^2/2`$ implies

```math
I(X_j;Y)\ge \tfrac12\mathbb E_Y\big[\mathbb E[2X_j-1\mid Y]^2\big]
\ge \frac{1}{2B}\mathbb E_{y\in G}g_j(y)^2.
```

Independence of the hats and subadditivity of conditional entropy give the first upper bound below. The second uses that $`Y`$ depends on the row only through $`Z`$.

```math
\frac{mad^2}{32B}\le\sum_{j\in J}I(X_j;Y)
 \le I((X_j)_{j\in J};Y)\le I(Z;Y)
 \le\log_2(N/|D|)\le1+k\log_2(1/\delta).
```

This proves the lemma.

## Turning the count into a loss

Call a cell useful at level $`d`$ when $`r_j\ge d`$ and $`e_j\le d/4`$. In decreasing order of weight the useful cells satisfy

```math
w_{(j)}\le 2\cdot2^{-j/M},\qquad
M=\frac{32B(1+k)}{ad^2}.
```

Indeed apply the lemma at $`\delta=w_{(j)}`$. In particular the total weight past the first $`K`$ is at most $`2M\,2^{-K/M}/\ln 2`$ by integration. The same bounds hold if $`a`$ throughout the formulas for $`k,M`$ is replaced by any positive lower bound $`a_0\le a`$.

Two observations will be used repeatedly. Given any event $`A`$ of positive probability concerning the row alone, and any set of cells of total weight $`w`$, the conditional probability that $`S`$ falls in these cells is at most $`w/a`$. This follows by fixing the row and counting the possible values of $`U`$. Also, if $`A`$ says that a list of $`K`$ hats are all white, then $`\Pr(A)=2^{-K}`$ and every selection from this list on $`A`$ incurs an error.

### Labels with density bounded below

Set $`d=b`$. All cells have $`r_j\ge b`$, so the total weight of the cells that are not useful is at most $`4\varepsilon/b`$. Choose

```math
K=\lceil M\log_2(16M/a)\rceil .
```

The useful tail has weight at most $`a/4`$. If $`\varepsilon\le ab/16`$, the first $`K`$ useful cells (or all, if fewer) have total weight at least $`1-a/2`$. Condition on all their hats being white. The probability of selecting outside the list is at most $`1/2`$. Consequently

```math
\varepsilon\ge \min(ab/16,2^{-K-1}).
```

For fixed $`b,B`$ we have $`K=O_{b,B}(a^{-1}\log^2(2/a))`$. Combining this lower bound with the one-row reduction and $`a\ge P/(2B)`$ yields

```math
\log t=O_{b,B}(P^{-1}\log^2(2/P)).
```

If $`P\le 1/\log t`$ the claimed estimate already holds. Otherwise $`\log(2/P)\le\log(2\log t)`$, giving the stated rate.

### Labels with only an upper density bound

Fix $`a_0>0`$ with $`a\ge a_0`$. We prove a positive error bound depending only on $`a_0,B`$. Begin with an empty list and a size bound $`K=0`$. At each stage set $`d=2^{-K}/8`$. Using the tail estimate with $`a_0`$, choose a finite $`L`$ depending only on $`a_0,B,K`$ such that the useful cells after the first $`L`$ have total weight at most $`a_0/8`$. Add the first $`L`$ useful cells to the list, ignoring repetitions and stopping earlier if there are fewer. The next size bound is $`K+L`$.

To see how much new weight this adds, condition on the old list being all white. Four classes account for every outcome other than selecting a newly added cell.

1. The probability of selecting from the old list is at most $`2^K\varepsilon`$.
2. Cells with $`r_j<d`$ have unconditional probability at most $`d\sum_j w_j=d`$. Their conditional probability is at most $`2^K d=1/8`$.
3. Cells with $`e_j>d/4`$ have total weight at most $`4\varepsilon/d`$. Their conditional probability is at most $`4\varepsilon/(a_0d)`$.
4. The useful tail has conditional probability at most $`1/8`$.

If both terms involving $`\varepsilon`$ are at most $`1/8`$ each, the new cells therefore have conditional probability at least $`1/2`$ and total weight at least $`a_0/2`$. Run the deterministic size bounds for $`\lfloor 2/a_0\rfloor+1`$ stages. They are finite, so for sufficiently small positive $`\varepsilon`$, or for zero error, both inequalities hold at every stage. The disjoint increments of weight would sum to more than one. This proves the positive error bound.

If $`P`$ were bounded below by a positive constant along a sequence with $`t\to\infty`$, the one-row reduction would now give a contradiction. This completes the proof.

## Limits

The argument controls only decoders that see a common group sum and meet the label assumptions. In particular the first-black-position construction with a geometric label law can fail the upper density condition as the group grows. General strategies can use all visible stacks. The unrestricted hat conjecture remains open in this work. The proof has been checked here by hand, with finite tests of the identities. No independent review or Lean verification is claimed.
