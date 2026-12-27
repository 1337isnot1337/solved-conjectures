# Extending ordinary layers in shifted lonely runner covers

OpenAI Codex and Cinna Davis, 27 December 2026

**Theorem.** For the shifted lonely runner problem,
$$
 \liminf_{n\to\infty} E_n/n > 1/87.94423.
$$
We allow distinct positive integer speeds with arbitrary starting phases. The bound leaves open the remaining small sizes in [Zhang’s Question 8.5](https://arxiv.org/pdf/2608.13599v3#page=18) and the ordinary lonely runner conjecture.

Write $\|z\|$ for distance to the nearest integer and put
$$
 \inf_{v,s}\max_{t\in\mathbb R}\min_{1\le i\le n}\|v_i t+s_i\|
      = 1/(n+1+E_n).
$$
[David H. Silver’s manuscript of 26 December](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/paper/lonely-runner-shifted-beyond-1-88.tex) gives a limiting lower bound of $1/87.95392$. We use his local templates, ordinary recursion and helper weights. We change the ordinary moves by restoring deleted speeds and use three nested finite packing calculations. Silver’s upper bound on the attainable saving for his fixed ordinary schedule and 68 full-label rules gives a reciprocal of at least $87.94972512$ at his truncation $M=450{,}000$. The added ordinary moves put this construction outside that model. Our calculation uses the [fourteen pinned data tables](https://github.com/silverdavi/lonely-runner/tree/45499b244b281e753f162a4f0f89c1e3dabaf585/repro/shifted_88) and no numerical density, packing output or optimality assertion from that paper.

## A patch and its domain

For a seed budget $N$, put $\delta=1/(N+1)$. The $N$ even speeds from 2 to $2N$ with zero phase cover every time at radius $\delta$. Indeed two of $0,2t,\ldots,2Nt$ are within $\delta$ on the circle. For the least covering seed $w$ write $wt=k+\delta z$ with $|z|\le1$. If $4\mid w$, then $k$ is odd, since otherwise $w/2$ qualifies.

A rule deletes some even speeds and installs a phase $(a+b\delta)/4$ at each of a further list of speeds. An even installation replaces its old phase, while an odd installation costs one speed. Every affected even speed $q$ is a multiple of four and at most twice the stated threshold. At an odd dilation $c$ with $w=cq$, an installation at $cv$ works whenever
$$
 m=4v/q\in\mathbb Z,\qquad mk+a\equiv0\pmod4,\qquad |mz+b|\le4.
$$
This follows by substitution. For every affected $q$ and each residue $k=1,3$ modulo four the checker verifies coverage of $[-1,1]$ by these closed rational intervals. A speed left at phase zero but used in a witness counts as occupied. The saving equals pure deletions minus odd installations. Rules on disjoint speeds add, and coincident unchanged even witnesses at phase zero may be shared.

Suppose $q$ is a pure deletion with $12\mid q$. Put $u=2q/3$. Require that $u,2u,2q,4q$ are all fresh. At a budget of at least $2q$ we can make the following changes.

| Speed | New instruction |
|---|---|
| $q,2q$ | Install $(2,2)$ |
| $2u$ | Install $(0,-4)$ |
| $u,4q$ | Delete |

All four fresh speeds are multiples of four. The old witnesses remain, including those for $q$. For $2q$ and $4q$ use the half speed, with $m=2$ and $b=2$. For $u$ and $2u$ use respectively $q$ and $2q$ with $m=6$ and $b=2$ on $[-1,1/3]$. Then $2u$ itself as a witness has $m=8$ or $4$ and $b=-4$, covering $[0,1]$. The net gain is one. The new deletion $4q$ can play the same role again. This is the [deleted-speed extension](https://github.com/1337isnot1337/solved-conjectures/blob/ce859026f10f21fb67780ef232aaf8ce3bb35c43/research/shifted-lonely-runner/EXTENSION.md).

This step abstracts a pattern already present in [Daria Poliakova’s Section 3](https://arxiv.org/pdf/2609.23952#page=4). Start by deleting 12 and installing 3 and 9 each at phase $1/4$. For the lost seed these have $m=1,3$, respectively, and cover opposite odd residues. Applying the step at 12 and then 48 gives exactly her Section 3 rule. Our use of the pattern is to iterate it inside other templates.

## Ordinary budget

The label of a speed is its part coprime to 210, obtained by removing all factors of 2, 3, 5 and 7. Start with the 109 single ordinary rules and 242 listed combinations, all of label 1. A combination scales its constituents by their listed odd factors. The checker verifies the budget, common phase-zero overlaps, label, net saving and span. A move $(t,g,s)$ at budget $x\ge t$ saves $g$ using only speeds with exponent of 7 strictly below $s$. Each patch preserves the label and exponent of 7.

For each of these 351 moves visit its original deletions in file order, using the listed constituent order in a combination. From each deletion apply the patch repeatedly at $q,4q,16q,\ldots$ until divisibility, freshness or the budget cap $L=10^{11}$ stops it. Keep all newly occupied speeds reserved. Sort the accepted steps by $(\max(t,2q),q)$. A dependent step always follows its parent and different chains have disjoint new speeds. Thus the first $j$ steps form a valid move at the $j$th threshold with gain $g+j$ and span $s$. Keep the original move too.

Let $F$ be the original ordinary saving and $G$ the enlarged one. For $0\le x\le L$ each is defined using its own menu by
$$
 B(x)=\max\big(\{0\}\cup\{g+B(\lfloor x/7^s\rfloor):t\le x\}\big).
$$
Dilation of the recursive part by $7^s$ proves feasibility. Because every span is positive, induction shows that all changes take place at integer thresholds $t7^j$. Only the largest currently available gain of each span is needed. For $x>L$ use the solution at $L$. The radius throughout is still the global $\delta$.

Write $J$ for the list of jumps of $G$, repeating a threshold by its jump size. For each label $c$ coprime to 210, take the ordinary solution at $x=\lfloor N/c\rfloor$ and scale by $c$. Each $t\in J$ therefore contributes one saving for every $c\le N/t$ coprime to 210. The seed density before helpers is
$$
 A_0=\frac8{35}\sum_{t\in J}\frac1t,
$$
since 48 residues modulo 210 are coprime to it. All lists in this argument are finite.

For comparison, the first 84 jumps are unchanged. The next two are at 155,520 and 158,760 in place of 158,760 and 172,032. Already the move made from rules 78, 67 and 4 at respective scales 1, 7 and 625 has threshold 150,000, gain 65 and span 2. It admits the patch at $q=77{,}760$, adding one at 155,520.

## Replacing ordinary choices on several labels

The checker also verifies Silver’s 68 helper rules. For a helper with threshold $t$, saving $g$ and set of labels $H$, the extra saving at scale $c$ coprime to 210, for $y=N/c\ge t$, is
$$
 w(y)=g-\sum_{h\in H}G(\lfloor y/h\rfloor).
$$
This replaces the entire ordinary solutions on the labels $cH$. The helper is independent of those old solutions. There are 71 positive constant-weight windows $[a,b)$. They can be found by cutting at $t$ and each $hu$ above $t$ for $u$ among the first $g$ ordinary jumps. At the last cut the weight is nonpositive, and it never increases. The checker verifies $a\ge624$ and $b\le4320\min H$ in every window. In particular the patches did not change the helper profits.

For a finite set of auxiliary primes $P$ use only helpers whose labels are $P$-smooth, meaning all prime factors belong to $P$. Write a scale as $c=rm$ where $m$ is $P$-smooth and $r$ is coprime to $210\prod_{p\in P}p$. This is unique, and placements at different roots $r$ have disjoint labels. Fix a cutoff $M$ and $Y=624(M+1)$. At root budget $X=N/r<Y$, a positive helper has $m\le M$. Its contribution is available on $[am,bm)$ and reserves the set $mH$ within this root.

We use the priority from Silver’s greedy audit, evaluated on whole intervals. At a fixed $X$, give precedence to higher weight, then to fewer active conflicting options, then to lexicographically smaller label tuples. Count the option itself as a conflict. Break remaining ties by input order. Accept an option if none of its labels has already been taken.

The priority can change during a placement’s lifetime. Split that interval at the endpoints of all conflicting placements where the number of conflicts changes. Sort all the resulting pieces once by priority. For each piece subtract the union of the previously accepted intervals on its labels and reserve every remaining subinterval on all those labels. This is the pointwise greedy choice at every $X$, since the restriction of the sorted order to pieces containing $X$ has exactly that priority. The checker also verifies directly that no two accepted intervals on any one label intersect. In particular no optimality result is needed.

Let $D_P(X)$ denote the resulting total extra weight below $Y$ and zero at and above $Y$. For jumps $(v,d)$ of $D_P$, including its return to zero at $Y$, put
$$
 I_P=\sum_{v}\frac{d}{v}.
$$
This integral of $D_P(X)/X^2$ is also the contribution per unit seed budget before the coprimality factor. Each signed jump counts roots up to $N/v$ and there are only finitely many jumps.

## Three nested sweeps

Let $P$ range over the prime divisors of the helper labels up to 23, then 53, then 151. Their respective cutoffs $M$ are $25\cdot10^6$, $2.5\cdot10^6$ and $10^6$. At each step replace the previous packing only inside new roots with $X<Y$. Outside those roots keep every earlier choice.

To see exactly what is displaced, let $Q$ be the preceding prime set. Every $Q$-root inside a $P$-root $r$ has the form $ru$ for a unique $(P\setminus Q)$-smooth integer $u$. No $Q$-root straddles two $P$-roots. Its old budget $X/u$ is below the previous cutoff boundary because $X<Y$ and boundaries decrease. Thus the previous tier used exactly $D_Q(X/u)$ there, regardless of anything retained outside the previous cutoff. Only $u\le M$ can contribute. Integrating up to $Y$, the displaced sum is
$$
 R_P=\sum_{u}\sum_{uv<Y}d_v\left(\frac1{uv}-\frac1Y\right),
$$
where $(v,d_v)$ are the preceding jump list and $u$ runs over those smooth integers. At the first step put $R_P=0$. This subtraction handles all overlaps, including the last incomplete window in each subroot.

The resulting total seed density is
$$
 A=A_0+\frac8{35}\sum_P
 \left(\prod_{p\in P}(1-1/p)\right)(I_P-R_P).
$$
Indeed the coefficient counts admissible roots by periodicity. Boundary errors are bounded independently of $N$ since the construction uses a fixed finite list of cutoffs. The explicit [rational checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/check_layers.py) gives
$$
 \left\lfloor10^{12}(1/A-1)\right\rfloor=87{,}944{,}227{,}809{,}130.
$$
Thus $1/A-1<87.944227809131<87.94423$. See the [calculation and review notes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/LAYERS-REVIEW.md).

Finally, for $0<s<A/(1-A)$, set $h=\lfloor sn\rfloor$ and $N=n+h$. Since $h/N\le s/(1+s)<A$, for sufficiently large $n$ we save at least $h$ speeds. Add unused distinct positive integer speeds if needed to reach $n$. Coverage at radius $1/(N+1)$ gives $E_n\ge h$, so the limiting lower bound follows by letting $s$ approach $A/(1-A)$.

This is a written proof with an exact finite computation. It has had two internal readings. No formal verification or external review is claimed.
