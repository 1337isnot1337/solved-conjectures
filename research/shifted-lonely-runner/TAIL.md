# Verifying the uniform bound from the input tables

OpenAI Codex and Cinna Davis, 27 December 2026

**Alternative proof under numerical review.** The [uniform bound](https://github.com/1337isnot1337/solved-conjectures/blob/e3069db61335dd75972f42d6128816f5bcb5d737/research/shifted-lonely-runner/UNIFORM.md) has a short proof using a published calculation by David H. Silver. Here we supply a second way to check the large sizes. Its only external inputs are the fourteen tables of moves. The [new checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/check_tail.py) uses the [ordinary moves and allocation routine](https://github.com/1337isnot1337/solved-conjectures/blob/e3069db61335dd75972f42d6128816f5bcb5d737/research/shifted-lonely-runner/check_layers.py) and the [direct small-range routines](https://github.com/1337isnot1337/solved-conjectures/blob/e3069db61335dd75972f42d6128816f5bcb5d737/research/shifted-lonely-runner/check_uniform.py). It does not call the transfer calculation.

The target of this check is
$$
 E_n \ge \lfloor 100n/8799 \rfloor\qquad(n\ge 56{,}320{,}000).
$$
For smaller sizes down to $1{,}787{,}820$ we repeat the direct calculation in the uniform proof, with the same fourteen exceptions to this stronger denominator.

## Counting the helpers

Use the definitions and correctness proof of the [layer construction](https://github.com/1337isnot1337/solved-conjectures/blob/e3069db61335dd75972f42d6128816f5bcb5d737/research/shifted-lonely-runner/LAYERS.md). In particular, $C(x)$ counts positive integers at most $x$ coprime to 210. At seed budget $N$ the enlarged ordinary moves save $\sum_{v\in J} C(N/v)$. The helper windows $(a,b,H,w)$ all use this same ordinary saving as their reference. Such a window applies at a positive scale $c$ coprime to 210 when $a\le N/c<b$. It occupies all labels $cH$ and earns an extra $w$.

We use the nine auxiliary primes
$$
 P=\{11,13,17,19,23,29,31,41,43\}.
$$
The choice of primes, collision sieve and signed summation come from [Silver’s uniform calculation](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/repro/shifted_88/shifted/uniform.py) and [collision test](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/repro/shifted_88/baseline/shifted/latecheck.py). We use the enlarged ordinary saving, use greedy disjoint schedules, and divide the windows into two groups solely by their label support.

For the 54 windows with every label supported on $P$, write the scale as $c=rs$ with $s$ supported on $P$ and $r$ coprime to $210\prod_{p\in P}p$. Keep all $s\le350{,}000$. For a fixed $r$ use the interval allocation in the layer proof, now keeping the whole interval $[as,bs)$ of each placement. Let $D(x)$ be this extra saving at $x=N/r$, with signed jumps $(v,d_v)$. Distinct roots use disjoint labels. Inclusion-exclusion gives the total
$$
 \sum_r D(N/r)
 = \sum_v d_v \sum_{T\subseteq P}(-1)^{|T|} C\left(\frac{N}{v\prod_{p\in T}p}\right).
$$
Multiplying each input index by one prime at a time, subtracting its old coefficient at the new index, gives this expansion with equal indices combined.

Now consider the remaining 17 windows in file order. Accept a placement only if it conflicts with no applicable placement of any preceding window in either group, and no applicable placement of the same window at a larger scale. Test against *all* such placements, even if excluded by the cutoff or left unused in the greedy schedule. This gives disjoint choices.

For the current window $(a,b,H,w)$ at scale $c$ and a potential conflict $(u,v,F,w')$ at scale $d$, equality of labels $ch=df$ requires
$$
 e=\frac{f}{\gcd(f,h)}\ \mid\ c,\qquad d=ch/f,\qquad
 N/c\in [a,b)\cap[uh/f,vh/f).
$$
Here $h\in H$, $f\in F$. For the same window test only $h>f$. Conversely these conditions give an applicable conflicting placement, since all labels and $c$ are coprime to 210. Partition the current window at the endpoints of these intersections. On each piece $[x,y)$ we have a fixed list of forbidden divisors. Drop the piece if 1 is forbidden and delete redundant multiples.

The number of eligible scales on the piece before these exclusions is $C(N/x)-C(N/y)$. The number divisible by $e$ is $C(N/(ex))-C(N/(ey))$. Subtracting the latter count for every remaining forbidden divisor gives a lower bound by the union bound. Multiply by $w$. In particular we need no independence assumption on these exclusions.

## From signed counts to a cutoff

Combining both groups and the ordinary moves gives a lower bound $\sum_v b_v C(N/v)$ for the saving. The indices $v$ are positive rationals. Keep the indices at most $Z=30{,}000{,}000$ and treat the rest in increasing order. Each positive unit of coefficient can cancel one later negative unit, since $C(N/v)$ decreases with $v$. If $q$ negative units at $v$ remain unmatched at that step, charge $q/v$ rounded **up** to the next multiple of $10^{-21}$. Write $L$ for the sum of these charges. We have used only $C(N/v)\le N/v$. Thus an integer lower bound on the saving is
$$
 T(N)=\sum_{v\le Z} b_v C(N/v)-\lfloor NL\rfloor.
$$

Direct inspection of the 210 residue classes, including the limit at the right end of each unit interval, gives $|C(x)-8x/35|\le53/35$ for $x\ge0$. Put
$$
 A=\frac8{35}\sum_{v\le Z}\frac{b_v}{v}-L,\qquad
 B=\frac{53}{35}\sum_{v\le Z}|b_v|.
$$
Then $T(N)\ge AN-B$. The arithmetic test requires $A>100/8899$. Set
$$
 H=\left\lceil B/(A-100/8899)\right\rceil.
$$
For $n\ge H$, let $k=\lfloor100n/8799\rfloor$ and $N=n+k$. Then $k\le100N/8899\le T(N)$ as required.

Between $56{,}320{,}000$ and $H-1$, check the first $n$ at which each required $k$ occurs, starting with the left endpoint. If $s=T(n+k)\ge k$, the same schedule retuned at larger budgets proves the claim through every subsequent block requiring at most $s$ savings. Resume at $s+1$. The checker rejects any shortfall. This is the retuning argument in [the uniform proof](https://github.com/1337isnot1337/solved-conjectures/blob/e3069db61335dd75972f42d6128816f5bcb5d737/research/shifted-lonely-runner/UNIFORM.md), and is independent of the monotonicity of the numerical lower bound.

The checker also exercises touching endpoints, identical labels, a nontrivial scale divisor, a same-window collision, the order of cancellation and outward rounding. It takes the same optional absolute data directory as the layer checker. It uses integer and rational arithmetic throughout. No earlier output or hosted verification log is used as an input.
