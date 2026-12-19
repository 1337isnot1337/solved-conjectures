# Consecutive sums and a question of Erdős on reciprocal growth

**Theorem.** There is a strictly increasing sequence $`A=(a_n)`$ of positive integers in which no term is the sum of two or more consecutive terms, and for all sufficiently large real $x$,

```math
 H_A(x):=\sum_{a_n\lt x}\frac1{a_n}
 \asymp (\log\log x)^2.
```

All logarithms are natural. Call a list satisfying the avoidance condition *admissible*. By positivity, any prohibited sum would consist entirely of terms earlier than the term it represents.

In [*Some of my forgotten problems in number theory*, pp. 42–43](https://hrj.episciences.org/125/pdf#page=9), Erdős gives the condition (19), notes that one can achieve a lower bound of order $`\log\log x`$ in (20), and suggests at the top of p. 43 that this may be best possible. The theorem disproves that suggestion. The quotient by $`\log\log x`$ tends to infinity along the full real axis. The sequence still has logarithmic density zero. The two zero-density questions in [Erdős problem 839](https://www.erdosproblems.com/839) are separate.

## 1. Preserving most prefix sums

The sum $n$ of $r$ consecutive terms of an arithmetic progression of integers satisfies $`r\mid 2n`$. We want to keep this restriction for most windows even after avoiding a prescribed set of forbidden values. Deleting a single point can change many long sums. Replacing groups of terms while preserving their total confines the damage to windows with an endpoint inside a changed group.

**Lemma.** Let $N$ be a power of two. Take $N$ cells of four consecutive integers each, partitioning $`[a,a+4N)`$ for an integer $a$. The reference list is

```math
 a+1,\ a+5,\ \ldots,\ a+4N-3.
```

If a set $T$ forbids at most $`N/2`$ integers in this interval, we can take an increasing list of $N$ allowed integers in the interval with the same total as the reference list. At most $`4|T|`$ of its prefix sums differ from the corresponding reference prefix sums. For each length $r$, at most $`8|T|`$ consecutive sums $n$ can fail $`r\mid 2n`$.

**Proof.** Call a group of $m$ consecutive cells good if it contains at most $`m/2`$ forbidden integers. Start with the whole group, which is good. At a single good cell keep the reference point. For a larger good group, split into equal halves and recurse if both halves are good.

Otherwise, write $b$ for the group's first integer and $`z=b+2m-1`$ for the mean of its reference points. Among the $`2m-1`$ disjoint pairs $`(z-d,z+d)`$ with $`1\le d\le 2m-1`$, at most $`m/2`$ pairs meet $T$. Choose any $`m/2`$ remaining pairs and put their entries in increasing order. This preserves both the number and total of the group's terms. A bad half contained more than $`m/4`$ forbidden integers, so the sum of the sizes $m$ of all groups replaced in this way is at most $`4|T|`$ by disjointness.

Every prefix ending at a group boundary has unchanged sum. A window between two unchanged prefixes has its reference sum. For fixed $r$ a given exceptional prefix can occur as either endpoint of at most two windows in total. This proves the lemma.

## 2. Estimates for one stage

We use [Kevin Ford, *The distribution of integers with a divisor in a given interval*, Corollary 2, p. 372](https://arxiv.org/pdf/math/0401223v5#page=6). Put $`\delta=1-(1+\log\log 2)/\log 2>0`$. A weakened form for a fixed ratio of eight is

```math
 \#\{m\le Z:\exists\,r\mid m,\ y\lt r\le 8y\}
 \ll Z(\log y)^{-\delta}
 \quad (y\text{ large},\ Z\ge y^2).
 \qquad (1)
```

Here $m,r$ are positive integers. In Ford's notation $`Y=\min(y,Z/y)+3=y+3`$, so we may drop his additional saving in $`\log\log Y`$.

Let $X$ be a large power of two and put

```math
 L=\log X,\quad D=2^{\lfloor\sqrt L\rfloor},\quad
 k=\left\lfloor\frac{\delta\log L}{4\log 17}\right\rfloor,
 \quad M_i=XD^{i-1}\quad(1\le i\le k).
```

At this stage we will use the intervals $`I_i=[M_i,2M_i)`$. They are disjoint, and $`M_k/X\le X^{1/10}`$ for large $X$ since $`k\log D=O(\sqrt L\log L)=o(L)`$.

For $`j\lt i`$ put $`R=M_i/M_j`$. A sum $`n\in I_i`$ of $r$ terms from $`I_j`$ requires $`R/2\le r\le 2R`$. If $`r\mid2n`$ then $`2n`$ has a divisor in $`(R/4,2R]`$. Apply (1) with $`Z=4M_i`$ and $`y=R/4`$. We have $`D\le R\le X^{1/10}`$, so $`Z\ge y^2`$ and $`\log y\gg\sqrt L`$. Uniformly in $i,j$, all these divisible cases together forbid at most

```math
 C M_i L^{-\delta/2}
 \qquad (2)
```

distinct values for this pair of intervals, for an absolute constant $C$.

## 3. Extending an arbitrary prefix

Let $F$ be an admissible finite list of sum less than $X$. We will append one point from the lower half of each $`I_i`$ and $`M_i/8`$ points from the upper half. We do this in order of increasing $i$.

At interval $`I_i`$, let $S_i$ be the set of sums in $`I_i`$ of consecutive terms already chosen. Select a point $u$ in the lower half outside $S_i$. Enlarge $S_i$ to $T_i$ by adjoining every value in $`I_i`$ of the form $u$ plus a nonempty suffix sum of the earlier list. In the upper half $`[3M_i/2,2M_i)`$ apply the lemma with $`N=M_i/8`$ cells and forbidden set $T_i$. Call the resulting list the *core* of $`I_i`$. Append $u$ followed by this core.

No sum landing in $`I_i`$ can use two terms from $`I_i`$. A consecutive sum using some earlier terms and exactly one term from $`I_i`$ must use $u$. Hence the two exclusions ensure admissibility. We verify below that $`|S_i|\lt M_i/16`$ and $`|T_i|\lt M_i/16`$, so both selections are possible.

Write $`b_i=|T_i|/M_i`$, $`B=|F|\lt\sqrt{2X}`$ and $`H=2M_k/X`$. Any relevant sum contains at most $H$ terms from the stage because each is at least $X$. We bound costs assuming the construction has succeeded through $`I_{i-1}`$.

* A sum wholly in $F$ is less than $X$. A sum crossing from $F$ into the stage is specified by a suffix of $F$ and at most $H$ new terms. This costs at most $BH$ values.
* Split the earlier part of the stage into the successive singletons and cores. At most $`2kH^2`$ blocks of length at most $H$ cross a boundary between these pieces. At each boundary specify how many terms lie on either side. A singleton alone cannot reach $`I_i`$.
* For sums inside core $j$, the divisible cases cost (2). For each length the lemma allows at most $`8|T_j|`$ exceptions. There are at most $`2R`$ possible lengths, giving at most $`16R|T_j|=16M_i b_j`$ further values.
* After choosing $u$, the suffix exclusion costs at most $`B+H`$ values. A relevant suffix either consists of at most $H$ stage terms or begins in $F$ and includes every stage term so far.

Since $`H\le2X^{1/10}`$ and $`k=O(\log L)`$, the join and suffix costs total at most $`X^{2/3}`$ for all large $X$. Consequently the bound for $`|S_i|/M_i`$ and, for **any** permitted choice of $u$, the bound for $b_i$ are both

```math
 \alpha+16\sum_{j\lt i} b_j,
 \qquad \alpha=X^{-1/3}+Ck L^{-\delta/2}.
```

Inductively this is at most $`\alpha 17^{i-1}`$, by summing the geometric series. The bound is uniformly $`o(1)`$ because $`17^k\le L^{\delta/4}`$. In particular it is below $`1/16`$ even before $u$ is chosen, and remains so afterwards. This completes the induction.

All terms in the new list are distinct positive integers below $`2M_k`$. Their total is below $`(2M_k)^2\lt X^3`$.

## 4. A single sequence at all cutoffs

Set $`X_t=2^{3^t}`$ and start at a sufficiently large integer $t$ with the empty list. Use Section 3 at each $`X=X_t`$. The prefix sum condition persists because $`X_{t+1}=X_t^3`$. Every prohibited relation in the infinite list would already occur at a finite stage.

The $`1+M_i/8`$ points in $`I_i`$ contribute between $`1/16`$ and $1$ to the reciprocal sum. There are $`k\asymp\log\log X_t\asymp t`$ intervals in stage $t$. If $`X_t\le x\lt X_{t+1}`$, the completed stages through $`t-1`$ already contribute $`\gg t^2`$, and all stages through $t$ together contribute $`O(t^2)`$. Since $`\log\log x\asymp t`$ throughout that range, this proves the theorem.

See the [sources and verification notes](reciprocal-sources.md) for the scope of the result.
