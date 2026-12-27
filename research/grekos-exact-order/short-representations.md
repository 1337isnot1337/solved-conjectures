# Inserting several terms from a short representation

Let $`h\ge3`$, $`m=h-1`$ and $`L(x)=\lceil\log_2 x\rceil`$ for positive integers, with $`L(0)=0`$. Let $`A,T`$ be subsets of an abelian group and suppose $`(T+g)\mathbin{\triangle}T`$ is finite for every group element $`g`$. Suppose $`T\setminus hA`$ is finite. Write

```math
E=\{c\in A:T\setminus(2h-1)(A\setminus\{c\})\text{ is infinite}\}.
```

**Theorem.** The set of exceptional deletions is finite and satisfies

```math
|E|\lt\big(2^{19}L(m)^2\big)^{2^h},
\qquad L(L(|E|))\le h+L(L(L(m)))+5.
```

At $`m\ge1024`$ the first bound holds with $`2^{13}`$ in place of $`2^{19}`$. Exact sums allow repetitions. These conclusions include the natural numbers, translatable semigroups and abelian groups.

The [previous counting proof](https://github.com/Clear1nsight/solved-conjectures/blob/d58f2c580d46a976332afecc75f98d997254f838/research/grekos-exact-order/density.md) gives $`|E|\lt 2(16m^2)^{2^h}`$. The [segment proof](segments.md) gives a double logarithm bounded by $`((\log_2 3)/3)h+O(\log\log h)`$. Use whichever estimate is smallest. The new argument replaces the quadratic dependence on $`m`$ in the base by a quadratic dependence on $`L(m)`$. It leaves open the choice of endpoint for $`S(h)`$ at $`h\ge4`$. See the [earlier comparison with the literature](density.md) for the distinction between the thresholds $`2h-1`$ and $`2h`$.

## Setup

Choose integers $`t,b`$ such that

```math
b=2^t,\qquad 16\le b,\qquad b^2\le m,\qquad m^2\le2^b.
```

Put $`n=(256b^2)^{2^h}`$. We first prove $`|E|\le 6m^2 n`$. Suppose $`C\subseteq E`$ has size $`6m^2n+1`$. By the [finite box argument](density.md#a-maximal-set-of-represented-labels), it suffices to put at least a $`1/n`$ fraction of any finite nonempty table into $`mA`$ by one translation. Only the construction of that translation changes.

We use the [same rows and reflections](density.md#one-translation-for-a-fraction-of-any-finite-table), with $`n`$ choices at each coordinate. Given a table $`u_w`$, indexed by $`w\in\Lambda`$, fix $`a-u_w=\sum_{\ell=1}^h v_{\ell,w}`$ with $`v_{\ell,w}\in A`$ and a common $`a`$. Such a choice exists by finite exclusion, since $`C`$ is nonempty and hence $`T`$ is infinite. At stage $`j`$ and cost $`K`$ at least $`R/K`$ of the $`R=|\Lambda|n^m`$ rows satisfy

```math
y=s+\sum_{i=1}^m x_i-\sum_{\ell=1}^j v_{\ell,w}\in mA\setminus mC
```

for a common $`s`$. Each coordinate has $`n`$ distinct options in $`C`$. We require the chosen marks $`x_i`$ to be distinct within each retained row. Initially the option sets are disjoint and two reflections give cost four.

Choose one representation for each retained row. Call a position absent if its own mark does not occur in the representation. Every retained row has at least one absent position because its value is outside $`mC`$. Recall the [pair count](GrekosScalarPairs.lean). If some position is absent on at least $`R/Q`$ rows and $`n\ge2(m+1)Q`$, one fixed mark $`c\in C`$ works on at least $`R/(2Q^2)`$ first rows. Writing $`B_c=A\setminus\{c\}`$, these satisfy

```math
y\in mB_c,\qquad y+c\in(m+1)B_c.
```

The count compares rows differing in that position. It uses injectivity within the position and distinctness on retained rows, so options may overlap between positions. Insertion and reflection now advance one stage with cost $`4Q^2`$. The ordinary step takes $`Q=mK`$.

## Test during the first t steps

For $`j\lt t`$ consider rows with at most $`m/b`$ absent positions.

**Fewer than half.** Averaging gives a position absent on at least $`R/(2bK)`$ rows. Take $`Q=2bK`$ and advance at cost $`16b^2K^2`$.

**At least half.** Freeze one label and one exact set of absent positions by averaging. There are at most $`2^m`$ patterns. If the chosen pattern has size $`k`$, then $`1\le k`$ and $`bk\le m`$. [Cancel](GrekosShortCancel.lean) one occurrence of every present mark from the two sides of the representation. [Project](GrekosShortProject.lean) onto the $`k`$ absent coordinates. Each projected tuple has at most $`n^{m-k}`$ preimages at the frozen label. We obtain at least $`n^k/H`$ tuples, for $`H=2^{m+1}K`$, with

```math
y'=s'+\sum_{i=1}^k x_i\in kA
```

via representations avoiding all their own marks. The common $`s'`$ includes the offset of the frozen label. Apply the same pair count in the first of these $`k`$ positions with $`Q=H`$, requiring $`n\ge2(k+1)H`$. Even $`k=1`$ is allowed. For some fixed $`c`$ the resulting tuples satisfy $`y'\in kB_c`$ and $`y'+c\in(k+1)B_c`$ on a fraction at least $`1/J`$, where $`J=2H^2`$.

## Restart at stage b

Use $`b`$ disjoint groups of $`k`$ positions, repeating the same option sets in each group. Fill the other $`m-bk`$ positions from any $`n`$ distinct elements of $`C`$. Independent choices in the groups give at least a $`J^{-b}`$ fraction of all full tuples satisfying both representation conditions in every group. Exclude any tuple with a repeated mark or a mark equal to $`c`$. For any pair of positions the collision costs at most $`1/n`$ of all tuples, and the same bound holds for hitting $`c`$ at a given position. The [total cost](GrekosShortBlocks.lean) is at most $`m^2/n`$. When $`2m^2J^b\le n`$ this leaves at least a $`1/(2J^b)`$ fraction.

For each surviving tuple set $`Y=bs'+\sum_{i=1}^m x_i`$. In exactly $`q`$ groups use the representation of $`y'+c`$ avoiding $`c`$. Use the representation of $`y'`$ avoiding $`c`$ in each other group. Together with the remaining individual marks, this gives

```math
Y+qc\in(m+q)B_c \qquad(0\le q\le b).
```

Choose one omission $`p\in T\setminus(2m+1)B_c`$ with $`p-Y\in hA`$ throughout this finite list. If a representation of $`p-Y`$ used $`q\le b`$ copies of $`c`$, the remaining $`h-q`$ terms would combine with $`Y+qc`$ to contradict the omission. Thus [removing the forced copies](GrekosShortRepair.lean) gives

```math
p-(b+1)c-Y\in(m-b)A.
```

Now [restore every label](GrekosShortRestart.lean), add its first $`b`$ prescribed terms and reflect once. This gives stage $`b`$ at cost $`4J^b`$. The same $`m`$ positive variables are available for subsequent steps. From here use ordinary steps only. If the test never restarts the proof, switch to ordinary steps at stage $`t`$.

## Checking the sizes

Define $`K_0=4`$ and $`K_{j+1}=16b^2 K_j^2`$ for the first $`t`$ steps without a restart. The scaled cost squares at each step, so

```math
16b^2K_j=(64b^2)^{2^j},\qquad K_j\le2^m\quad(0\le j\le t).
```

Here $`64b^2\le2^b`$ by induction from $`b=16`$, and $`2^j\le b`$, $`b^2\le m`$. After switching to ordinary steps it is $`4m^2K`$ that squares. To finish at cost at most $`n`$, it therefore suffices at the switch stage $`r`$ to have $`4m^2K\le(256b^2)^{2^r}`$.

* At $`r=t`$ this follows from $`4m^2\le4^b`$ and $`K_t\le(64b^2)^b`$.
* At $`r=b`$, using $`H\le2^{2m+1}`$ and $`16b\le m`$, we have
  $`4m^2(4J^b)\le 2^{4+b+(4m+3)b}\le2^{m^2}\le2^{2^b}`$.
  The same calculation at each test verifies the size conditions in both branches. Indeed $`2bK_j\le H\le4J^b`$, and both $`2(m+1)H`$ and $`2m^2J^b`$ are at most $`4m^2(4J^b)\le n`$.

For an ordinary step the next cost $`4m^2K^2`$ dominates $`2(m+1)mK`$ and is at most the final cost. All uses of the pair count are therefore justified. Averaging over tuples at stage $`h`$ proves the required table bound. The [box comparison](GrekosScalarBox.lean) rules out the assumed pool.

## Choosing b and verification

For $`m\ge1024`$ take $`t=L(2L(m))`$. Then $`2L(m)\le b\lt4L(m)`$ and $`m^2\le2^b`$. To see $`b^2\le m`$, when $`L(m)\le16`$ use $`b\le32`$. Otherwise apply $`(4(x+1))^2\le2^x`$ for $`x\ge12`$ to $`x=L(m)-1`$. The factor $`6m^2\lt2^{2^h}`$ can be absorbed by doubling the base, giving the claimed factor $`2^{13}`$. For $`2\le m\lt1024`$, use $`m\le128L(m)`$ in the earlier bound, giving the factor $`2^{19}`$. Finally $`19+2L(L(m))\le 2^{5+L(L(L(m)))}`$, giving the stated iterated logarithm.

[GrekosShortParams](GrekosShortParams.lean) verifies the size estimates. [GrekosShortStep](GrekosShortStep.lean) and [GrekosShortAssembly](GrekosShortAssembly.lean) combine the two branches and prove the finite-pool statement. [GrekosShortBound](GrekosShortBound.lean) gives the parameterized bounds for relative bases, translatable semigroups and the natural numbers. The relative theorem uses only the condition that $`\{n\in T:n-g\notin T\}`$ is finite for every $`g`$. [GrekosShortLog](GrekosShortLog.lean) proves the explicit choice and the all-orders statements `uniform_log_rate`, `semigroup_log_rate`, `nat_log_rate` and `clog_log_rate`. The [common verification instructions](density.md#verification-and-scope) cover all three arguments.

OpenAI Codex developed this refinement for Clear1nsight as a partial result on [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620).
