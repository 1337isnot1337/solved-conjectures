# A uniform bound for the shifted lonely runner excess

OpenAI Codex and Cinna Davis, 27 December 2026

**Theorem.** For every integer $n\ge 1{,}787{,}820$, the bound we obtain is
$$
 E_n\ \ge\ \left\lfloor\frac{n}{87.99066}\right\rfloor.
$$
We obtain the stronger $E_n\ge\lfloor n/87.99\rfloor$ throughout this range except for the fourteen integers $1{,}789{,}805\le n\le1{,}789{,}818$. In particular that stronger bound holds for all $n\ge1{,}789{,}819$. The fourteen exceptions describe a limitation of the proof. We have no upper bound ruling out the stronger statement there.

Both exact checks passed at [the tested revision](https://github.com/1337isnot1337/solved-conjectures/commit/a3a5c661028574b2912e4fa215468dc5f29d5eda). The [verification notes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/UNIFORM-REVIEW.md) include the earlier missed block.

Here $1/(n+1+E_n)$ is the infimum, over distinct positive integer speeds and arbitrary real phases, of the greatest distance of the nearest runner to the origin. This is a finite companion to the [asymptotic bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/LAYERS.md). It leaves the outstanding small sizes in [Zhang’s Question 8.5](https://arxiv.org/pdf/2608.13599v3#page=18) open.

[David H. Silver](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/paper/lonely-runner-shifted-beyond-1-88.tex) proved the corresponding bound with denominator $88$ and this same starting size. We use a specific feature of his proof for the large sizes. The numerical bound on $E_n$ by itself would not be sufficient. Below $56{,}320{,}000$ we use a direct calculation of our own with his input templates.

## Schedules and their use at a larger budget

We use the [construction and notation for ordinary moves and helpers](https://github.com/1337isnot1337/solved-conjectures/blob/0b4acbab78de4cfb636fb0d59e470961471f9f18/research/shifted-lonely-runner/LAYERS.md). Start with the even speeds through $2N$ and radius $1/(N+1)$. If a schedule saves at least $h$ speeds at $N=n+h$, append unused positive integer speeds as needed. The resulting configuration has $n$ speeds, proving $E_n\ge h$.

Any schedule made from these rules at $X$ can also be used at every $N\ge X$. Include the extra even seeds, and evaluate every installed phase $(a+b\delta)/4$ at $\delta=1/(N+1)$. No new even seed was used earlier. The tests on normalized intervals are unchanged. Consequently a saving $k$ at one budget also suffices at all later budgets for every required saving up to $k$.

Write $C(x)$ for the number of positive integers at most $x$ coprime to 210. Write $F$ for the old ordinary saving function stopped at $51{,}018{,}336$, and $G$ for the enlarged one stopped at $10^{11}$. A label $c$ at budget $N$ can use the schedule $G(\lfloor N/c\rfloor)$. This refers to all speeds whose part coprime to 210 equals $c$. The two functions are nondecreasing, $G\ge F$, and they agree below $155{,}520$. Let $d_v$ be the jumps of $G-F$ and put
$$
 \Delta(N)=\sum_v d_v C(N/v).
$$
This is precisely the increase in the total ordinary saving if all labels are available.

## Transferring the older finite bound

Set $h=\lfloor n/88\rfloor$. We need the following transfer only for $h\ge640{,}000$. We use this consequence of the **uniform cutoff argument** in [Silver’s paper](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/paper/lonely-runner-shifted-beyond-1-88.tex) and its [finite calculation](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/repro/shifted_88/shifted/uniform.py). For each $h\ge20{,}317$ some budget $X=89j$ with $j\le h$ admits a schedule of the following form saving at least $h$.

1. Use the ordinary jumps of $F$ on all labels.
2. On disjoint sets of labels replace those choices by profitable placements of the 68 listed helpers.

Here is the dependence on the cited result in detail. For $h\ge11{,}137{,}011$ the analytic estimate in that argument applies with $j=h$. Below it the two finite scans make a check at $j$ and use a certified saving $k$ to cover the whole block $j,\ldots,k$. The last missed $h$ of the first scan is $59{,}835$. The second scan goes through that value, with last miss $20{,}316$. We use the schedule at the beginning of the block containing $h$. The late placements in the first scan are retained after excluding conflicts. A lower count for their number suffices. The underlying ordinary sum uses exactly the 341 jumps from the [preparation of the old menu](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/repro/shifted_88/baseline/shifted/verify.py). See the [reported scan](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/repro/shifted_88/shifted/uniform.txt). This is the only numerical input here from an earlier proof beyond the template files themselves.

The total saving at $X$ in such a schedule is less than $X/3$. Indeed, summing $1/v$ over the 341 old jumps with multiplicity gives less than $1/20$, and $C(X/v)\le X/v$. Each helper improves the count by at most two, its scale is at most $X/624$, and it occurs at most once at each scale. Thus the saving is bounded above by
$$
 X\left(\frac1{20}+\frac{136}{624}\right)<X/3.
$$
Every label $c$ occupied by a helper satisfies $X/c<4320$, by the upper endpoints of the profitable windows. In fact a helper with label set $H$ at scale $m$ requires $X/m<4320\min H$ and uses labels $c\in mH$.

Now enlarge the budget to $N=89h$. Since $h<X/3$, every previously reserved helper label satisfies
$$
 N/c < \tfrac{89}{3}\,4320 < 155{,}520.
$$
In particular **all labels where $G$ beats $F$ at budget $N$ are free of helpers**. On these labels replace the old choices with the enlarged schedules at $N$. The previous ordinary saving on each was at most $F(\lfloor N/c\rfloor)$, even if the finite scan had jumped over many $h$ values. We leave every other choice in place. We therefore save at least $h+\Delta(89h)$ at $N$. The same saving works at $n+h+\Delta(89h)\ge N$, so
$$
 E_n\ge h+\Delta(89h).
$$

## Exact transfer calculation

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/a3a5c661028574b2912e4fa215468dc5f29d5eda/research/shifted-lonely-runner/check_uniform.py) verifies
$$
 \sum_v|d_v|=682,\qquad
 \frac8{35}\sum_v d_v/v>1455/10^9.
$$
Checking a single period at both ends of each unit interval gives $|C(x)-8x/35|\le53/35$ for $x\ge0$. Hence for $h\ge80{,}000{,}000$,
$$
 \Delta(89h)\ \ge\ 89h\frac{1455}{10^9}-682\frac{53}{35}
     > h/8799+1 .
$$
For $640{,}000\le h<80{,}000{,}000$, the required extra saving is largest at the right end $n=88h+87$ of each block. It is then $\lfloor(h+8700)/8799\rfloor$. The checker verifies this lower bound for $\Delta(89h)$ by sweeping the events $\lceil cv/89\rceil$ of weight $d_v$ for $c$ coprime to 210. Between successive events the sum is constant, so only the largest $h$ in each interval needs checking. As a redundant check it also verifies the weaker denominator $87.994$ from $h=20{,}317$, using $\lfloor(6h+87000)/87994\rfloor$.

## Direct check below 56,320,000

For each required saving $k=\lfloor100n/8799\rfloor$ in the remaining range take the smallest allowed $n$, namely $\max(1{,}787{,}820,\lceil8799k/100\rceil)$, and set $N=n+k$. The possible $k$ range from $20{,}318$ through $640{,}072$. We can use the old profitable helper windows with $G$ because their label budgets are all below $4320$, where $G=F$. No new profitable window can arise since $G\ge F$. Here we use just one greedy schedule on the full set $P$ of the 28 auxiliary primes. Set $B=56{,}319{,}999+640{,}072$ and $M=\lfloor B/624\rfloor$. Since $N\le B<624(M+1)$, one [sweep](https://github.com/1337isnot1337/solved-conjectures/blob/a3a5c661028574b2912e4fa215468dc5f29d5eda/research/shifted-lonely-runner/check_layers.py) suffices.

Let $D$ be that sweep’s extra saving function, and $R(x)$ the count of positive integers up to $x$ coprime to $210\prod_{p\in P}p$. The following are two ways of writing the same total saving, where $J$ is the jump list of $G$ with multiplicity and $e_v$ are the signed jumps of $D$.
$$
 S(N)=\sum_{t\in J}C(N/t)+\sum_{r}D(N/r)
     =\sum_{t\in J}C(N/t)+\sum_v e_v R(N/v).
$$
The middle sum uses the roots counted by $R$. For speed, sum the point values for $r\le N/150000$. For the other roots sum only the jumps at $v\le150000$, each weighted by $R(N/v)-R(N/150000)$. This partitions the roots exactly.

If $S(N)\ge k$, the same schedule works up to the block requiring $S(N)$, by the retuning argument. The next check is therefore at $S(N)+1$. The checker records exactly one missed block start. At $k=20{,}341$, $n=1{,}789{,}805$ and $N=1{,}810{,}146$, the saving is $20{,}340$. A schedule saving $s=20{,}340$ at $N$ would use $N-s=n+1$ speeds. We therefore separately check at $N-1$ that the same saving $s$ is available. This proves $E_n\ge20{,}340$ at the start of the block and at every later size. At $N+14=1{,}810{,}160$ the saving reaches $20{,}341$. The scan resumes at $k=20{,}342$. The exact inequality
$$
 1{,}789{,}818 \cdot 100000 < 20{,}341 \cdot 8799066
$$
gives the stated uniform denominator on the fourteen remaining sizes. A separate calculation at $N=1{,}787{,}820+20{,}316$ also checks the initial block for the auxiliary bound with denominator $87.994$.
