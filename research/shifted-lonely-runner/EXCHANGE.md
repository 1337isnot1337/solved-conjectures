# A ten-speed saving at budget 864 in the shifted lonely runner problem

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110)

**Research draft.** Independent readings and the new full replay are pending. The argument below gives a local replacement, a proposed improvement of the limiting bound to
$$
 \liminf_{n\to\infty} E_n/n > 1/87.91172,
$$
and a way to fill the fourteen gaps in the [earlier bound with denominator 87.99](https://github.com/1337isnot1337/solved-conjectures/blob/dbc8ea1320993a715f1574c15076c43ebde1025a/research/shifted-lonely-runner/UNIFORM.md). The last section describes a further finite computation. We leave the outstanding small sizes in [Zhang's Question 8.5](https://arxiv.org/pdf/2608.13599v3#page=18) open.

For $n$ distinct positive integer speeds $v_i$ and real starting phases $s_i$, write
$$
 \inf_{v,s}\max_{t\in\mathbb R}\min_i \|v_it+s_i\|=1/(n+1+E_n),
$$
where the norm means distance to the nearest integer.

## The speed 243

We use David H. Silver's [rules for shifted covers](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/repro/shifted_88/shifted/rules.txt#L3) and the [layer construction](https://github.com/1337isnot1337/solved-conjectures/blob/dbc8ea1320993a715f1574c15076c43ebde1025a/research/shifted-lonely-runner/LAYERS.md). Silver's rule on line 3 saves eleven speeds at budget 880. Remove all its instructions at multiples of eleven. In the interval test below the only gap is for $q=324$, $k=1\bmod 4$, at $3/5<z\le1$. The unused odd speed 243 with phase $1/4$ covers that entire residue case. This costs one speed and lowers the required budget to 864.

The seeds at budget $N$ are the even speeds through $2N$ at phase zero. They cover all times at radius $\delta=1/(N+1)$ by the pigeonhole principle applied to $0,2t,\ldots,2Nt$ modulo one. If the least covering seed $q$ is divisible by four, write $qt=k+\delta z$ with $|z|\le1$. Then $k$ is odd, as otherwise $q/2$ works.

In the table $(a,b)$ at $v$ means use phase $(a+b\delta)/4$. The rule deletes 27 even speeds, changes or reserves 41 even speeds and installs 17 odd speeds. Even speeds outside the table stay at phase zero. A reserved speed at phase zero may be used as a witness.

| Instruction | Speeds |
| --- | --- |
| Delete | 16, 20, 40, 56, 64, 100, 108, 140, 160, 180, 200, 224, 252, 256, 280, 288, 360, 504, 900, 960, 1200, 1260, 1296, 1344, 1536, 1680, 1728 |
| $(0,-8)$ | 72, 1512 |
| $(0,-4)$ | 32, 80, 128, 400, 576 |
| $(0,0)$ | 1440 |
| $(0,4)$ | 112, 216, 320, 448, 512, 560 |
| $(0,6)$ | 720 |
| $(1,-3)$ | 35 |
| $(1,-1)$ | 81, 105 |
| $(1,0)$ | 243 |
| $(1,1)$ | 315, 945 |
| $(2,-6)$ | 1080 |
| $(2,-2)$ | 84, 168, 240, 324, 336, 384, 420, 480, 540, 672, 768, 840 |
| $(2,2)$ | 24, 36, 48, 60, 96, 120, 192, 300, 432, 600, 648, 756, 864 |
| $(3,-3)$ | 189 |
| $(3,-1)$ | 21, 75, 225, 675 |
| $(3,0)$ | 15 |
| $(3,1)$ | 25, 45, 135, 405 |
| $(3,3)$ | 63 |

For each affected even $q$, the next table lists multipliers $m$. Read the phase at $v=mq/4$. The entry works on
$$
 I_m=\left[\frac{-4-b}{m},\frac{4-b}{m}\right]
 \quad\text{when}\quad mk+a\equiv0\pmod4.
$$
These conditions follow by substituting $qt=k+\delta z$. In each cell the listed intervals cover $[-1,1]$ in order. For example, at $q=36$, $k=3\bmod4$, speeds $63,81,72$ give $[-1,1/7],[-1/3,5/9],[1/2,3/2]$. At $q=324$, the two single witnesses are $243$ and $81$.

| $q$ | $k=1\bmod 4$ | $k=3\bmod 4$ |
| --- | --- | --- |
| 16, 40, 64, 200, 288 | 6, 8 | 6, 8 |
| 20 | 5, 7 | 3 |
| 24, 504 | 6, 12 | 6, 12 |
| 32, 80, 128, 400, 576 | 6, 4 | 6, 4 |
| 36 | 5, 8 | 7, 9, 8 |
| 48, 72, 96, 120, 168, 192, 240, 336, 384, 480, 600, 648, 672, 768, 840, 864, 960, 1080, 1200, 1296, 1344, 1512, 1536, 1680, 1728 | 2 | 2 |
| 56, 160, 224, 256, 280, 360 | 8, 6 | 8, 6 |
| 60, 100, 180, 300, 540, 900 | 1 | 3 |
| 84 | 1 | 3, 5 |
| 108 | 3 | 8, 7 |
| 112, 216, 320, 448, 512, 560 | 4, 6 | 4, 6 |
| 140, 324, 420, 1260 | 3 | 1 |
| 252 | 1 | 5, 3 |
| 432 | 6, 10 | 6, 10 |
| 720 | 4, 8, 6 | 4, 8, 6 |
| 756 | 1 | 5, 8 |
| 1440 | 4 | 4 |

All 68 even speeds are divisible by four and the largest is 1728. Multiplying every speed in the table by an odd $d$ preserves the test, now for the least covering seed $dq$, and requires $N\ge864d$.

## Exchanging two rules

The label of a speed is what remains after removing all factors of $2,3,5,7$. Before scaling, the new rule uses only label 1. The layer construction assigns to label $d$ an ordinary saving $G(\lfloor N/d\rfloor)$ unless some selected helper uses that label. A helper window $(u,v,H,w)$ at scale $c$ coprime to 210 occupies all labels $cH$, applies when $u\le N/c<v$ and saves $w$ more than their ordinary total. Selected helpers have pairwise disjoint label sets. We use only the 71 profitable windows of the layer construction.

Choose every positive integer $d$ satisfying
$$
 864\le N/d<880,\qquad \gcd(d,210)=1,\qquad 11\nmid d,\quad17\nmid d,\quad899\nmid d.
$$
The last test excludes exactly those $d$ divisible by both 29 and 31. Here $G(\lfloor N/d\rfloor)=9$, since the ninth and tenth ordinary thresholds are 768 and 960. At $11d,13d,17d,143d$ the ordinary saving is zero, since the first threshold is 96.

* If $d$ is free of helpers, use the new rule there. This saves one more speed.
* If a helper uses $d$, its scale is $d$, its labels are $d\{1,11\}$ or $d\{1,11,17\}$ and its extra saving is one. Remove it. Use the new rule at $d$ and the window $(624,1056,\{11,13,143\},1)$ at the same scale. This replaces a saving of ten by eleven.

Here is the full conflict check. For $q=1,13,143$, an old window can touch $qd$ only if $ch=qd$ for some $h\in H$. Thus $h/\gcd(h,q)$ divides $d$ and $[864h,880h)$ meets $[uq,vq)$. Filtering the windows by this last condition gives the following table. A factor larger than one in the third column rules out the row by our choice of $d$.

| $q$ | $h$ | $h/\gcd(h,q)$ | Window $[u,v)$ | Labels in the case of factor 1 |
| --- | --- | --- | --- | --- |
| 1 | 1 | 1 | $[840,960)$ | $\{1,11\}$ or $\{1,11,17\}$ |
| 13 | 13 | 1 | $[624,1056)$ | $\{11,13,143\}$ |
| 13 | 11 | 11 | $[624,1056)$ | |
| 13 | 17 | 17 | $[1092,1248)$ | |
| 143 | 143 | 1 | $[624,1056)$ | $\{11,13,143\}$ |
| 143 | 899 | 899 | $[5208,5568)$ | |

In the second case $11d$ was occupied by the helper just removed. The only remaining possibility for a helper on $13d$ or $143d$ would also have used $11d$, so both are free. Distinct eligible $d$ give disjoint sets $d\{1,11,13,143\}$, since the ratio of two eligible scales is less than $880/864$ when the larger is divided by the smaller. The smallest ratio of two different multipliers in that set is $13/11$. Thus all exchanges can be made at once.

## The extra saving

Write $C(x)$ for the count of positive integers at most $x$ coprime to 210. Inclusion and exclusion give the exact number of exchanges
$$
 B(N)=\sum_{e\mid 11\cdot17\cdot899}^{*}\mu_*(e)
 \left(C\left(\frac N{864e}\right)-C\left(\frac N{880e}\right)\right).
$$
The star takes only the eight products of subsets of $\{11,17,899\}$, with sign $(-1)^{\text{size of subset}}$. In particular
$$
 B(N)=\eta N+O(1),\qquad
 \eta=\frac8{35}\frac{10}{11}\frac{16}{17}\frac{898}{899}
 \left(\frac1{864}-\frac1{880}\right)=\frac{7184}{1747534635}.
$$

The [layer proof](https://github.com/1337isnot1337/solved-conjectures/blob/dbc8ea1320993a715f1574c15076c43ebde1025a/research/shifted-lonely-runner/LAYERS.md) gives a saving $AN+O(1)$ with $A>1/88.94423$. Every schedule it uses consists of the ordinary solutions and a disjoint selection from the windows above. We therefore obtain density at least $A+\eta$. For any $s<(A+\eta)/(1-A-\eta)$ with $s>0$, set $k=\lfloor sn\rfloor$ and $N=n+k$. For large $n$ the saving is at least $k$, and we can append unused speeds to reach $n$. Hence
$$
 \liminf E_n/n\ \ge\frac{A+\eta}{1-A-\eta}>\frac1{87.91172}.
$$

At $N=1{,}810{,}146$ the nine eligible scales are 2059, 2063, 2069, 2071, 2077, 2081, 2083, 2087 and 2089. The [previous calculation](https://github.com/1337isnot1337/solved-conjectures/blob/dbc8ea1320993a715f1574c15076c43ebde1025a/research/shifted-lonely-runner/UNIFORM-REVIEW.md) reports a saving of 20,340 there. The exchange raises this to 20,349. Only 20,341 are needed at $n=1{,}789{,}805$. The same schedule covers the next thirteen sizes by adding seeds and evaluating all phases with the new $\delta$, as in the uniform proof. This takes care of the only block where that proof missed the denominator 87.99.

## Finite calculation to be checked

The [new checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/shifted-lonely-runner/check_exchange.py) uses the three checkers and fourteen input tables of the [previous direct argument](https://github.com/1337isnot1337/solved-conjectures/blob/dbc8ea1320993a715f1574c15076c43ebde1025a/research/shifted-lonely-runner/TAIL.md). It adds $B(N)$ to the saving computed at each tested budget. This is valid for both the direct calculation and the signed lower bound $T(N)$ in the previous argument, since the latter bounds a particular disjoint selection of helpers from below.

The program starts at $D=87.94$ and can increase $D$ in steps of $1/10000$ up to 88. For a required saving $k$ it takes
$$
 n_0=\max(1{,}787{,}820,\lceil Dk\rceil),\qquad N=n_0+k.
$$
A witnessed saving $s\ge k$ at $N$ suffices for all required savings $k,\dots,s$ at their corresponding starting budgets, even if $D$ later increases. Indeed the budgets only go up, and every phase can be retuned as before. The program proceeds to $s+1$. If the saving falls short, it raises $D$ and tries the same $k$ again. Starting at $\lfloor1{,}787{,}820/88\rfloor$ covers the first required saving at any final $D\le88$.

Below $k=640{,}000$ the direct sweep uses the upper budget $89\cdot640{,}000$. From there the program uses $T+B$. It retains all sixteen signed terms of $B$ in bounding the discrepancy. If the resulting lower bound is $aN-b$ with $88.94a>1$, then $k\ge\lceil b/(88.94a-1)\rceil$ suffices without further checks because $N\ge88.94k$. No denominator from this additional computation is claimed until the replay succeeds.

If citing the exchange, please credit OpenAI Codex and [Cinna Davis](https://itsdavis.com/) and cite [Silver's source construction](https://github.com/silverdavi/lonely-runner/blob/45499b244b281e753f162a4f0f89c1e3dabaf585/paper/lonely-runner-shifted-beyond-1-88.tex).
