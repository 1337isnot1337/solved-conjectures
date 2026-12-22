# Long walks and wide spacing

[Back to the question](README.md) · [Counting](counting.md) · [Lean verification](verification.md)

It matters which parameter grows. Putting more marbles on a walk at fixed spacing creates more opportunities for a long straight run. Stretching the gaps between a fixed number of marbles makes a particular alignment unlikely. Here are the proofs of both statements.

Write $`c_n`$ for the number of walks of length $`n`$. Cutting a walk and translating the second part to the origin gives $`c_{m+n}\le c_m c_n`$. Walks that only go north and east give $`c_n\ge 2^n`$. Thus [subadditivity](../../lean/Conjectures/Asides/Xkcd2529Growth.lean) gives

```math
\mu=\lim_{n\to\infty} c_n^{1/n}=\inf_{n\ge1} c_n^{1/n}\ge2 .
```

## A finite lower-tail bound

Fix integers $`N\ge1`$ and $`t\ge1`$. Put $`r=N(t+1)`$, $`L=r+2`$, $`b=\max(0,\lfloor K/(5t)\rfloor-3)`$ and $`p=\Pr(M\le t)`$. Then

```math
p\le 2\left(1+\frac1{12c_{2L}}\right)^{-b}
\le 2\exp\left(-\frac b{24c_{2L}}\right).
```

A walk with score at most $`t`$ visits at least $`K/t`$ columns. It has no run of $`r`$ consecutive vertical steps, since even excluding the first vertex such a run contains $`t+1`$ marked times. Call a column long if it contains such a run.

**Where to insert a run.** Start at a visited column more than two columns away from either endpoint’s column. This excludes at most ten columns. Its highest vertex has two walk neighbors and at least one horizontal edge. Follow that edge. If the adjacent column has the same top height, use this edge. Otherwise the next column is taller. At its top a step back towards the first column is impossible, so the path uses the downward and forward edges there. Follow the forward edge. Either it joins equal tops or the third column is taller still.

In the latter case the third top must have a downward edge. If the rise was one unit, this gives a corner with the preceding horizontal edge. For a larger rise the two preceding columns are empty at the level just below the third top and above. These are precisely the [three cases](../../lean/Conjectures/Asides/Xkcd2529Exposure.lean) in the proof.

After a horizontal reflection or reversal as needed, use $`R,W,U,D`$ for right, left, up and down. The [replacement paths](../../lean/Conjectures/Asides/Xkcd2529Tower.lean) are

| Shape | Replace | With |
| --- | --- | --- |
| Equal tops | $`R`$ | $`U^L R D^L`$ |
| One-unit rise | $`R U`$ | $`U^{L+1}R D^L`$ |
| Larger rise | $`U`$ | $`W^2 U^{L-1} R D^{L-2} R`$ |

Each replacement adds $`2L`$ steps. The new interior sites are above the earlier tops, the endpoints stay fixed and all visited columns remain represented. At most two columns become long.

**Counting the inverses.** Let $`E_j`$ contain walks of length $`n+2Lj`$ with at least $`K/t`$ visited columns and at most $`2j`$ long ones. For a walk in $`E_j`$, choose any available starting column and make one insertion. On the output side, record the long column holding the upward leg, the shape, the horizontal sign and whether that column is the starting column or its neighbor. These last three labels have 12 possibilities. The top of the recorded column fixes the height of the replacement. Its vertices occur only once, so the directed path fixes its orientation. The [recovery argument](../../lean/Conjectures/Asides/Xkcd2529Recover.lean) gives

```math
|E_j|(K-10t)_+\le 24t(j+1)|E_{j+1}|.
```

Here $`x_+=\max(x,0)`$. The low-scoring walks belong to $`E_0`$. [Iterate](../../lean/Conjectures/Asides/Xkcd2529Many.lean) and use $`|E_s|\le c_n c_{2L}^{\,s}`$. Since $`5tb\le (K-10t)_+`$ and $`s!\binom bs\le b^s`$, this implies $`p\binom bs\le(6c_{2L})^s`$. Multiplying by $`(12c_{2L})^{-s}`$ and summing gives the first [tail bound](../../lean/Conjectures/Asides/Xkcd2529Tail.lean) by the binomial theorem. The second follows from $`\log(1+x)\ge x/2`$ for $`0\le x\le1`$.

For fixed $`N`$, take $`t=\lfloor a\log K\rfloor`$ with $`0\lt a\lt1/(2N\log\mu)`$. We have $`c_{2L}=K^{2Na\log\mu+o(1)}`$ and $`b`$ has order $`K/\log K`$. In fact, [the tail estimate](../../lean/Conjectures/Asides/Xkcd2529Log.lean) gives $`p\le2\exp(-K^d)`$ for any $`0\lt d\lt1-2Na\log\mu`$ and all sufficiently large $`K`$. Applying $`F\ge(t+1)(1-p)`$ for each such $`a`$ proves the [logarithmic lower bound](../../lean/Conjectures/Asides/Xkcd2529Log.lean),

```math
\liminf_{K\to\infty}\frac{F(N,K)}{\log K}\ge\frac{1}{2N\log\mu}.
```

## Why widely spaced marbles miss a line

We use three facts about uniform self-avoiding walks. All three are proved in the Lean dependency tree. [The lattice estimates](lattice.md) credit the earlier work and link the proofs.

1. Each of two fixed patterns occurs at least $`\alpha m`$ times in a length-$`m`$ walk except with probability exponentially small in $`m`$, for some common $`\alpha\gt0`$.
2. For each $`v\gt0`$, the chance that the maximum-coordinate diameter exceeds $`vm`$ is exponentially small in $`m`$.
3. The maximum excess $`u_N=\max_{0\le j\le N}(\log c_j-j\log\mu)`$ satisfies $`u_N=o(\sqrt N)`$.

Here is the key difficulty. A marble is part of a single path, so conditioning on other marbles can constrain its location. We use a count which remains valid after imposing restrictions that the local changes preserve.

### A reversible switch

Read the vertex list from tip to origin. In the notation of [the formal patterns](../../lean/Conjectures/Asides/Xkcd2529Slots.lean), the two words are

```text
short   LDLLLURULURRRDR
long    LDLULDLUUURDRURDR
```

Here L denotes a left step. Both connect $`(4,1)`$ to $`(4,2)`$ and cover the perimeter of the same four-by-four square of sites. The only sites the long path adds are enclosed by the short path. Neither exterior part of a walk containing the short path can reach these sites without revisiting a vertex. Either pattern can therefore replace the other.

For sufficiently large $`N`$, use an $`N`$-step block around a marked time, with the center at offset $`\lfloor N/2\rfloor`$. Take $`q=\lfloor N/10\rfloor`$ candidate starts on the left, starting at offset zero, and $`q`$ on the right, starting at $`N-q-18`$. Choose a short pattern on the left and a long one on the right. Exchange their lengths by replacing both. The [switch](../../lean/Conjectures/Asides/Xkcd2529Switch.lean) shifts the intervening list two positions to the right. It preserves the exterior and total length. Its inverse uses the same left start and a right start two positions later.

Let $`\mathcal F`$ be any family of walks closed under these moves and their inverses. Count moves with their two start labels. Write $`R(w),L(w)`$ for the forward and inverse counts, both at most $`q^2`$, and $`\Delta=R-L`$. Across a switch each relevant occurrence count changes by at most 250. Indeed, only starts near the two replacements can lose their local pattern, and the shift by two in the middle contributes only end terms in a sum over consecutive starts. Thus $`\Delta`$ changes by at most $`1000q`$. Counting each labelled move once at each end gives

```math
\sum_{w\in\mathcal F}\Delta(w)^2
=\sum_{w\to v}\big(\Delta(w)-\Delta(v)\big)
\le 1000q^3|\mathcal F|.
```

Consequently $`z\sum|\Delta|\le1001q^2|\mathcal F|`$ whenever $`0\le z\le\sqrt q`$. See [the scan estimate](../../lean/Conjectures/Asides/Xkcd2529Scan.lean), [double counting](../../lean/Conjectures/Asides/Xkcd2529Transport.lean) and [imbalance bound](../../lean/Conjectures/Asides/Xkcd2529Imbalance.lean).

### Many possible times, few hits

Fix a line unchanged by switches in this block. It may depend on the rest of the walk. Choose $`D\ge1`$ and $`h=\lfloor\sqrt N/(10D)\rfloor`$. For sufficiently large $`N`$, $`h\ge D`$ and $`(Dh)^2\le q`$. A block is good when each forward window has at least $`\alpha q`$ occurrences of its required type and the central $`4h`$ steps have diameter at most $`h/D`$.

For $`0\le t\lt h`$, let $`U_t`$ mean the vertex at center plus $`2t`$ lies on the line and the diameter condition holds around that shifted vertex. For a fixed walk, if one of these events holds, its window contains every candidate vertex. One coordinate is injective along the line and the vertices are distinct. So at most $`h/D+1\le2h/D`$ events hold.

Put $`A_t=\sum_{w\in\mathcal F}R(w)\mathbf 1_{U_t(w)}`$. A switch carries $`U_t`$ exactly to $`U_{t+1}`$. Hence $`A_t\le A_{t+1}+\sum|\Delta|`$. Average these iterated inequalities over $`t`$. The few possible hits give $`\sum_t A_t\le 2h q^2|\mathcal F|/D`$. Using the imbalance bound with $`z=Dh`$ yields

```math
A_0\le\frac{1003q^2}{D}|\mathcal F|.
```

Each good block contributes at least $`\alpha^2q^2`$ forward choices, so the fraction with a good block whose center hits the line is at most $`1003/(D\alpha^2)`$. Choose $`D`$ large enough to make this at most $`\eta=e^{-B}`$ for any prescribed $`B\gt0`$. This is the [block estimate](../../lean/Conjectures/Asides/Xkcd2529Window.lean).

### Counting all blocks

Use disjoint blocks at all $`K-1`$ interior marbles. For a line fixed by two other marks, goodness and incidence in any other disjoint block survive the current switch. Applying the block estimate repeatedly bounds the chance of good hits in $`s`$ specified free blocks by $`\eta^s`$. This [product bound](../../lean/Conjectures/Asides/Xkcd2529Blocks.lean) requires no independence assumption.

The chance that one isolated block is bad is at most $`3\exp(3u_N-bh)`$ for some $`b\gt0`$. For each of the two pattern windows and the diameter window, split into at most three pieces, ignore intersections between them and apply facts 1 and 2. For large $`N`$ this bound is at most $`\exp(-bh/2)`$ by fact 3. Cutting the full walk into the blocks and two end pieces gives the [bound](../../lean/Conjectures/Asides/Xkcd2529Defects.lean) for any prescribed set of $`s`$ bad blocks,

```math
\exp\big((K+1)u_N-sbh/2\big).
```

Choose a pair of marks defining a maximizing line, including the final marble if it lies on that line. Apart from these two, every hit is either in a bad block or a good free block. For $`M\ge2+2\rho K`$, at least one category contains at least $`\rho K`$ marks. Sum over at most $`2^K`$ subsets for each category and at most $`K^2`$ defining pairs for the good hits. Since $`u_N=o(h)`$, for every $`B,\rho\gt0`$ and all sufficiently large $`N`$ we obtain [the following estimate](../../lean/Conjectures/Asides/Xkcd2529Wide.lean) uniformly in $`K`$

```math
\Pr(M\ge2+2\rho K)\le(1+K^2)2^K e^{-B\rho K}.
```

## Consequences for the mean

For fixed $`K\ge2`$, take $`\rho=1/(2K)`$, then let $`B`$ grow. This sends $`\Pr(M\ge3)`$ to zero and the mean to two.

For any $`\epsilon\gt0`$ take $`\rho=\epsilon/4`$ and $`B`$ sufficiently large. This gives exponential decay in $`K`$ for $`M\ge\epsilon K`$ at all sufficiently large spacings. For the finitely many smaller spacings, a line with $`M`$ marbles forces diameter at least $`M-1`$. Apply fact 2 to each spacing and take the weakest rate. Thus [the following estimate holds](../../lean/Conjectures/Asides/Xkcd2529Uniform.lean) for some $`c_\epsilon\gt0`$ and all large $`K`$,

```math
\sup_{N\ge1}\Pr(M\ge\epsilon K)\le e^{-c_\epsilon K}.
```

It follows that $`F(N,K)/K`$ tends to zero uniformly in $`N`$ as $`K`$ grows. For bounded $`K\ge2`$, use the limit for fixed $`K`$ separately for each value. Together, for $`K\ge2`$, these give [the joint limit](../../lean/Conjectures/Asides/Xkcd2529Means.lean) $`(F(N,K)-2)/K\to0`$ as $`NK\to\infty`$.

Two comparisons hold for each individual walk. Write $`d`$ for its diameter in the maximum norm. Then $`K/(d+1)\le M\le d+1`$ by [counting columns and using the injective coordinate](../../lean/Conjectures/Asides/Xkcd2529Diameter.lean). If $`M'`$ is the score from marking every positive step on the same walk, then $`M\le M'\le(1+2N(N-1))M`$. Assign each visited vertex after the start to its next mark, including itself if marked. There are at most $`1+2N(N-1)`$ possible offsets. On a fixed line, each offset sends its vertices to distinct marks on a parallel line. See [the spacing comparison](../../lean/Conjectures/Asides/Xkcd2529Offsets.lean).

## A separate conditional estimate

None of the conclusions above use this section. Here we take two extra hypotheses from Theorems A and B of [ZeHua Lu’s preprint, version 2](https://arxiv.org/abs/2612.12470v2). Let $`s(n)=\sqrt{\log n}`$. The [precise hypotheses](../../lean/Conjectures/Asides/Xkcd2529Gaps.lean) are, for some $`C,c\gt0`$ and all sufficiently large $`n`$,

```math
\log c_n-n\log\mu\le e^{C s(n)},\qquad
\Pr(d_n\gt n e^{-c s(n)})\le e^{-\sqrt n}.
```

Here $`d_n`$ is the diameter in the maximum norm. Set $`a=c/32`$ and $`x=e^{a s(n)}`$. Under those assumptions there is a constant $`B\gt0`$ such that whenever $`n=NK`$ is sufficiently large and $`K\ge2`$,

```math
\frac{x}{4N}\le F(N,K)\le 2+\frac{BK}{x}.
```

The lower bound follows from the diameter comparison on the event $`d_n\le n/x`$, which has probability at least one half. For the upper bound, put $`h=\lfloor n^{1/8}\rfloor`$, $`b=10h^3`$ and $`D=x^5`$. Consider three times with successive gaps at least $`b`$. Use the block estimate at the middle time with length $`b`$. Both exterior points stay fixed. The chance of a good hit is at most $`1003/(\alpha^2x^5)`$.

In an isolated window, each of the three failures has probability at most $`e^{-\sqrt{4h}}`$ for large $`n`$. The pattern windows have length $`h^3`$. For the diameter window use $`4x^5\le e^{c s(4h)}`$, since $`s(n)\le4s(4h)`$ eventually. [Cutting out each window](../../lean/Conjectures/Asides/Xkcd2529Spaced.lean) costs at most a factor $`\exp(3 e^{C s(n)})`$. By [the scale comparisons](../../lean/Conjectures/Asides/Xkcd2529Sizes.lean) the resulting failure probability is at most $`x^{-5}`$ per window. Thus any such triple is collinear with probability at most $`A/x^5`$, where $`A=1003/\alpha^2+3`$.

[Partition the marks](../../lean/Conjectures/Asides/Xkcd2529Residues.lean) by index modulo $`r=\lfloor K/m\rfloor+1`$, with $`m=\lfloor x\rfloor`$. Each class has at most $`m`$ marks, spaced at least $`Nr\ge n/x\ge b`$ steps apart. A line can score at most two within a class unless some triple there lines up. The chance of this is at most $`m^3 A/x^5`$ by a union bound. Even then there are at most $`m`$ hits. [Summing over classes](../../lean/Conjectures/Asides/Xkcd2529Subsample.lean) gives

```math
F(N,K)\le r(2+m^4 A/x^5)\le2+(4+2A)K/x.
```

In particular $`F\to2`$ if $`K\ge2`$ and $`\log K=o(\sqrt{\log n})`$. Lean checks [both implications](../../lean/Conjectures/Asides/Xkcd2529Conditional.lean). The two preprint estimates remain hypotheses.
