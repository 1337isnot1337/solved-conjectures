# Short prediction windows in the multicolour triangle problem

For a graph $G$, write $R_k(G)$ for the smallest order of a complete graph in which every colouring with at most $k$ edge colours contains a monochromatic $G$.

**Theorem.** There is an absolute $c>0$ such that, for all sufficiently large $k$,
$$
R_k(K_3)\ge\left(c\sqrt{\frac{k}{\log k\,\log\log k}}\right)^k.
$$

This improves the denominator in the question at https://www.erdosproblems.com/554 . Erdős and Graham ask whether $R_k(C_{2n+1})/R_k(K_3)$ tends to zero as $k\to\infty$ for each fixed $n\ge2$. The case $n=2$ is still open. The previous [single logarithm bound](https://github.com/1337isnot1337/solved-conjectures/commit/dae51f8493b2f3cba0df7d97f1b62c44809cec40) will let us restrict the new work to pairs of first classes with small symmetric difference.

There are two predictions in opposite directions. One uses a short window in a history and the other uses a much longer final part of the opposite history. We can try many windows without splitting up that final part. Its predictor learns enough to choose one successful window before having to use any of the final guesses. The purpose of the early part is to cover those cases in which none of the trials work. We give the timing in Section 5.

## 1. Parameters and the game

Use natural logarithms unless specified otherwise. Let
$$
B=\lceil 10\log_2 k\rceil,\quad
s=\left\lfloor\sqrt{\frac{k}{10^{18}B\log B}}\right\rfloor,\quad
m=\lceil10^8 s\log B\rceil,\quad
d_0=\lceil10^{11}sB\rceil,\quad
\ell=\lfloor m/B^{200}\rfloor .
$$
Only sufficiently large $k$ are at issue. In particular $m\ge k^{2/5}$, $d_0\le k/2$, and $\ell$ tends to infinity. Throughout the game $1\le j<s$.

Two players X and Y hold assignments of arrival times in $[j]$ to disjoint alphabets of size $d$ each. Each knows its own whole assignment. Each can name a set of symbols in the other alphabet at time $t$, using just that knowledge and the other assignment through time $t-1$. Then it sees all the arrivals of that assignment at time $t$. It can name each symbol at most once along any path. The players do not see each other's guesses. They win if at least one of them names a symbol at its arrival time.

**Game lemma.** Suppose $d<d_0$. Restrict to inputs in which at least $20m$ symbols are in arrival classes of size at most $\ell$. There are deterministic rules winning on every pair of such inputs.

Hereafter fix a split of each alphabet into $U$ of size $2m$ and $P$ of size $d-2m$. A time in $P$ is light if between one and $\ell$ of its symbols arrive then. There are at least $18m$ light arrivals in $P$ by the hypothesis, counting symbols. Let $C_i$ be the first time with at least $im$ light arrivals in $P$ so far, for $i=1,\ldots,9$. Through $C_i$ the count is less than $im+\ell$, so these cutoffs are distinct and observable on the other input.

Use the two intervals
$$
 I_1=(C_1,C_4],\qquad I_2=(C_6,C_9].
$$
Each contains at least $2m$ light arrivals. Call an input type zero if at least $m$ symbols of $U$ have arrived through $C_6$, and type one otherwise. In type zero the final guesses on this input will use $m$ symbols of $P$ unseen through $C_9$. In type one they will use $m$ symbols of $U$ unseen through $C_6$. The type can be determined on seeing the input through $C_6$. All orders, ties, and choices of strategies in existence statements are fixed in advance. A strategy may stop on an inconsistent prefix and always suppresses any repeated use of a symbol.

## 2. Predicting a record inside a window

Fix a positive integral power of two $q\le\ell$, allowing $q=1$. Put
$$
 W=q B^{40},\qquad r=\max(1,\lfloor q/B^{40}\rfloor).
$$
Times are offsets from a starting time already observed. A record consists of $B$ strictly increasing offsets in $[W]$. At each of the $B$ stages the predictor has $r$ new bins of symbols. Every bin of that stage contains at least one arrival at the corresponding recorded offset. In Section 3 we will specify how to obtain the record online, so the predictor actually learns each offset immediately after it occurs. Before learning it the predictor may try up to $r$ offsets, naming all symbols of a separate bin of that stage at each. It uses no bin at a later stage.

There is a table assigning a word of length $m$ over $[j]$ to each record, with the following property. For every $z\in[j]^m$ the list of records whose table word differs everywhere from $z$ has a prediction strategy guaranteed to hit a recorded offset.

To prove this, if a list is losing there must be at least $r+1$ different next offsets leaving a losing continuation once that offset is known. Otherwise aim at all such offsets until the next event and win on every remaining continuation. Guesses at the current stage have no cost for future stages. Iteration gives a complete tree of depth $B$ with $r+1$ children per fork, labelled by distinct offsets in increasing order. The $N=(r+1)^B$ leaves are distinct records on the list. There are at most
$$
 \binom{W}{r+1}^{(N-1)/r}
 \le (2e B^{80})^{2N}
$$
such trees since $q/r\le2B^{40}$. Choose the table words independently and uniformly. The probability of a losing list for any $z$ is at most
$$
 k^m(2e B^{80})^{2N}\exp(-Nm/j)<1.
$$
Indeed $m/j\ge10^8\log B$, $N\ge k^{10}$, and $m\le k$. Fix such tables. On an incomplete or inconsistent record the procedure still uses only its own bins, and stops by the end of the interval.

## 3. Trial schedules

A schedule is for one interval $I_i$ of the input being predicted. It contains $B^{10}$ trials. No symbols outside $P$ are used. A trial specifies a rank in $[2m]$, a scale $q$ as above, and $B$ groups of $r$ bins each. All bins across the entire schedule are disjoint. Write $T$ for their union. We will always have $|T|\le m$.

The anchor of a trial is the time of the specified light arrival counted from the start of $I_i$, counting symbols and breaking ties in fixed order. The trial seeks the next $B^{28}$ times strictly after the anchor in the interval when the class in $P$ has size in $[q,2q)$ and is light. Require all those times to be within $W$ of the anchor. Break them in order into $B$ successive packets of $B^{27}$ times. In packet $a$ record the first time when every bin in group $a$ contains an arrival, using its offset from the anchor. If there is no such time the trial fails. Thus a successful trial gives a record of Section 2. All detections use only the arrivals seen so far. In particular seeking each new recorded offset can start just after the previous one, passing or simulating any planned guesses at times outside the packet. It is enough simply to make the planned guesses whether or not the time will qualify.

Call a schedule good if at least $B+2$ trials succeed with pairwise disjoint sets of packet times. If at most $B$ symbols in $P$ have previously been spent, at least one of these trials still succeeds after their removal from the bins. In fact the bins of different trials are disjoint. The ranks, light times, and packet times are always computed from the original input.

**Sampling claim.** There is a distribution of schedules for which, on any fixed eligible input, the probability of a schedule that is not good is at most $\exp(-B^6)$.

First choose all ranks independently and uniformly, and independently choose the scales uniformly among the allowed powers of two. There are at most $B$ possible scales. Among the first $2m$ light arrivals of the interval some scale $q$ accounts for at least $2m/B$ of them. Fix it in this argument. Except for the last $B^{28}$ times of that scale, every time of this scale has $B^{28}$ later such times in the interval. The sum of the spans to those last required times is at most $B^{28} j$, since each successive gap is counted at most $B^{28}$ times. Hence the number of ranks at this scale unusable for lack of later times or for excessive span is at most
$$
 2q B^{28}+2q B^{28}j/W=o(m/B).
$$
While collecting $B+2$ suitable trials of this one scale, we may discard at most another $4q(B+2)B^{28}$ ranks to avoid overlap with the packets already chosen. Indeed overlapping runs of $B^{28}$ successive times of a fixed scale have starting indices differing by less than $B^{28}$. This further loss is $o(m/B)$ because $q\le \ell$. Until we have enough, the conditional probability of another suitable trial is at least $1/(3B^2)$. The chance of collecting too few is at most
$$
 \sum_{a=0}^{B+1}\binom{B^{10}}a(1-1/(3B^2))^{B^{10}-a}
 \le \exp(-B^7)
$$
for large $k$.

Given the ranks and scales, assign each symbol of $P$ independently to one bin or to none. Give a bin in a trial with parameter $r$ probability $1/(B^{16}r)$. The total probability of all bins is $B^{-5}$. If $r=1$, the chance of failure in a specified suitable packet is at most $\exp(-B^{11})$, by considering all its arrivals. If $r>1$, consider only the first time of a packet. The chance of some bin missing is at most $r\exp(-B^{24})$, by $q/r\ge B^{40}$. A union bound over the selected trials and packets suffices. Also $\mathbb E |T|\le d_0/B^5=o(m)$. Condition the assignment on $|T|\le m$, an event of probability at least $1/2$ for large $k$. The same factor of two in the failure bound is harmless. This proves the claim.

## 4. Early summaries and their schedules

Write $L=\lceil m/B^4\rceil$. We use two sorts of early summary on an input.

* The $P$ summary consists of the first $4B$ light times in $P$, each with its first arriving symbol in fixed order. It is determined by $C_1$, since $4B\ell<m$.
* For the $U$ summary watch the nonempty times in $U$. If a class of size at least $m/(4B)$ appears in the first $4B$ of these, stop at the first such class and use the index described below. Otherwise take the first $4B$ nonempty times and one symbol at each, as before. It suffices to watch through $C_6$ for a type zero input. Indeed fewer than $4B$ smaller classes cannot supply $m$ arrivals.

For the large classes in $U$, put $H=100 B$. At each time have $M=\lceil4m(16B)^H\rceil$ indexed sets of size $H$ in $U$. Include the time in the index. Require that every eligible class contain one whole indexed set at that time, and that any $a\le L$ distinct indices over all times have union of size at least $64a$. Use the least eligible index at the designated time for the summary.

These families exist by independent uniform sampling of sets. The chance of containment in a given eligible class is at least $(16B)^{-H}$ by successive sampling without replacement, using $H=o(m/B)$. The chance some containment requirement fails is at most $j2^{2m}e^{-4m}$. The chance of failure of expansion is at most
$$
 \sum_{a=1}^L [jM (2m)^{64}(32L/m)^H]^a=o(1).
$$
This counts choices of indices and a possible containing set of size $64a$. The bracket is at most $5k^{66}(512 B L/m)^H=o(1)$.

### Covering short lists of summaries

Any list of at most $L$ possible $P$ summaries can be hit by an adaptive rule using at most $B$ guesses on any path. The corresponding assertion for $U$ holds without the bound on the number of guesses.

For $U$, first handle all single-index entries of the list. Give each index 64 possible representatives, disjoint across indices, by Hall's theorem with 64 copies per index. Reserve one representative per index and guess it at the indicated time. The reservations can be made so at most $B$ of the $4B$ symbols of each other listed summary are reserved. Indeed choose independently and uniformly. The chance of too many in some summary is at most
$$
 L\binom{4B}{B}64^{-B}<1.
$$
A specified set of $B$ symbols can all be reserved only if in distinct groups of 64. There are no reservations for $P$.

For summaries with $4B$ events, use the list consistent with events already seen. If nonempty, choose a most frequent next event, meaning one exact pair of a time and a symbol. Aim at this pair until the next event, guessing only at the specified time if reached and only if the symbol is neither reserved nor spent. Detect the next actual event by the summary rule. A different event reduces the number of consistent entries at least by half, so there are at most $\log_2 L$ such steps on a listed path. When the actual event is the chosen one and no hit occurs, either its symbol was reserved or an earlier different event led to spending it. Each such earlier spend accounts for at most one later match, since the recorded symbols are distinct. An unhit listed path would therefore have at most $B+2\log_2 L<4B$ events. This proves coverage. For $P$ cap the rule at $B$ actual guesses, which cannot affect coverage since each guess before a hit on a listed path accounts for a different event and $\log_2 L+1<B$. Outside the intended type a rule may stop on any incompatible continuation or when its cutoff is reached. All decisions through a time use the actual events through that time, and guessing at that time precedes seeing those events.

### Choosing schedules for the summaries

Assign a schedule on the opposite alphabet to each $P$ summary for interval $I_1$ there, and to each $U$ summary for $I_2$ there. Do this separately for the two players. We can ensure that, for each fixed opposite input and each sort of summary, the list of summaries with a schedule that is not good on that input has size less than $L$.

Indeed assign schedules independently using Section 3. For either sort there are at most
$$
 N_0=j M+(kj)^{4B}
$$
possible summaries, with $\log N_0=O(B^2)$. The probability of some exceptional list is at most $k^d N_0^L\exp(-B^6 L)<1$ for large $k$. Here $d\le d_0=O(m B/\log B)$, so $d\log k=o(B^6L)$. We fix the assignments. Membership of a summary in this list depends only on the designated interval of the opposite input and the light counts defining it. In particular the exceptional list for $P$ summaries is determined through $C_4$ of the opposite input.

## 5. Combining the rules

In any direction, call the player trying the windows the first player for that direction. It has an early summary $h$ from its own input and a vector $z$ of the times of $m$ specified final symbols of its own input. It uses the schedule of $h$ to predict the other input. For every trial it uses Section 2 with $z$, so on a complete record either it hits or that record's table word agrees somewhere with $z$. Use the same omitted symbols in detecting the record and in making the bin guesses.

The other player can compute the list of bad summaries for that direction from its own full input. It uses Section 4 on the first player's input to hit this list. If the actual schedule is good, it reconstructs the trials on its own input, selects the first successful trial after any prescribed omissions, and uses that record's table word to guess the times of the first player's specified final symbols. No genuine match can be in the past. It does not need to know the vector $z$, just the identities and order of its symbols. These two rules together give a hit whenever the timing and spending conditions are met.

Here are the roles in full. A type zero first player uses its $U$ summary and tries $I_2$ of the other input. A type one first player uses its $P$ summary and tries $I_1$ of the other input. In the early part X assumes that Y has the **same** type, and Y assumes that X has the **other** type. Each uses the early list rule matching that assumption. Thus each player guesses on just one of the opposite $U,P$ for this purpose. On $P$ it stops at $C_1$, and on $U$ it stops at $C_6$. Exactly one assumption is correct.

The direction to be used is the one in which the player making the correct assumption is the responder, and the player making the incorrect assumption tries windows. The following table specifies the guesses in that direction. Types are ordered X then Y. All final symbol selections take the first $m$ available symbols in a fixed alphabet order.

| Types | First player | Trials on | Early list guesses by responder | Final guesses by responder |
| --- | --- | --- | --- | --- |
| $0,0$ | Y | $I_2$ of X | $U$ of Y | unseen $P$ of Y after $C_9$ |
| $0,1$ | X | $I_2$ of Y | $U$ of X | unseen $P$ of X after $C_9$, outside Y's schedule union |
| $1,0$ | X | $I_1$ of Y | $P$ of X | unseen $U$ of X after $C_6$ |
| $1,1$ | Y | $I_1$ of X | $P$ of Y | unseen $U$ of Y after $C_6$ |

We verify the rules before using the table.

1. A type one player always tries its scheduled windows on $I_1$, even if its early assumption will turn out to be right. The final vector for these trials is given by its own unseen $U$ after $C_6$. This is known from its own input. A type zero player waits through $C_6$ of the other input and tries its scheduled windows on $I_2$ only if its assumption was wrong. By then it knows both types.
2. If a player used early guesses on the other's $P$, omit the at most $B$ symbols so spent from the bins in every trial on that input. The guesses are through $C_1$ of that input, before the first possible trial. Both players can reconstruct the omissions when needed. Indeed the rule making those early guesses depends only on the early $P$ events of the input being predicted and the list determined through $C_4$ of the predictor's input. The responder has seen the latter through at least $C_6$ when it has to make final guesses. It knows the former from its own input. The test for a good schedule in Section 4 always uses the original bins. Section 3 guarantees a complete record after the prescribed omissions for any such schedule.
3. The responder guesses final symbols only after observing the indicated cutoff, hence knows the type, summary, and schedule of the first player. When the first player has type one, the responder's early guesses were on $P$ and all trial bins also lie in $P$, leaving its chosen $U$ untouched. When both types are zero, the responder makes no trial guesses, and its early guesses were on $U$. In the remaining case $0,1$ the responder Y has also tried $I_1$ on X. Its entire schedule union $T$ on that input is determined by Y's own $P$ summary. X knows it on seeing Y through $C_1$, well before X starts its $I_2$ trials on Y. Thus both can exclude precisely that union when choosing X's final symbols. There are more than $2m$ light arrivals still to come after $C_9$ and $|T|\le m$. The required $m$ symbols are available.

The two directions use separate calendars of observations. For instance, a player can compute any cutoff in its own input from the start. It has to wait for a cutoff in the other input only when that information is needed to predict the other input. The checks above show that all guesses respect this convention. They also show that the early list rules, the disjoint trial bins, and the final guesses never spend a symbol twice. The table therefore gives a hit in every case, proving the game lemma.

## 6. Retaining the histories and avoiding triangles

Put $t=\lfloor k/s\rfloor$. For a palette of $jt$ colours we use vertices that are ordered partitions into $j$ classes of size $t$. A colour's time is its class number. We maintain that an edge of colour $i$ joins histories with different times for $i$ and identical classes strictly before the earlier time. Start with one vertex for $j=1$.

At step $j+1$ all $t$-subsets $S$ of the new palette of $(j+1)t$ colours are candidate first classes. In each block $S$ prepend $S$ to a copy of the preceding family on the complementary palette, using a single relabelling throughout the block. For a pair $S,T$ use the two alphabets $T\setminus S$ in the old histories of $S$, and $S\setminus T$ in those of $T$. Write $d=|T\setminus S|$. Use a fixed order of the blocks for each pair.

When $d\ge d_0$, the game lemma of the [preceding bound](https://github.com/1337isnot1337/solved-conjectures/blob/dae51f8493b2f3cba0df7d97f1b62c44809cec40/research/erdos-554-odd-cycle-ratios/LOGARITHM.md) applies on a subalphabet of each side without any restriction on arrivals. To check the parameters, take the least sufficiently large integer $K$ for which
$$
 s'=\left\lfloor\frac{\sqrt K}{10^6\lceil 6\log_2 K\rceil}\right\rfloor\ge s.
$$
For large $k$ we have $K\le k^2$ and $s'\le2s$, the latter since an increment of $K$ increases the ratio by less than one. Also $\lceil 6\log_2 K\rceil\le2B$. The required $2\lceil10^9s'\lceil 6\log_2 K\rceil\rceil$ symbols per side fit within $d_0$.

For $d<d_0$ we need the game lemma here. For each fixed vertex of a block $S$, call a prospective partner $T$ bad if $d<d_0$ and fewer than $20m$ elements of $T\setminus S$ belong to classes of size at most $\ell$ in the restricted old history. We claim there are at most $e^t$ bad partners. To see this, there are fewer than $B^{204}$ old classes containing more than $\ell$ of the difference colours, since $d_0/\ell=O(B^{201}/\log B)$. Specify the exceptional classes, the fewer than $20m$ other difference colours, the deletions from $S$, and the additions from the exceptional classes. An upper bound, with $D=\lceil B^{204}\rceil$, is
$$
 k^{D+20m+2}
 \left(\sum_{a=0}^{d_0}\binom t a\right)
 \left(\sum_{a=0}^{d_0}\binom{Dt}a\right).
$$
For large $k$, $t\ge10^{18}s B\log B-1$, $t=O(s B\log B)$, $d_0<t/2$, and $\log(t/d_0)=o(\log B)$. Using $\sum_{a=0}^r\binom n a\le(r+1)(en/r)^r$ for $1\le r\le n/2$, the logarithm of the display is bounded by
$$
 (D+20m+2)\log k+2\log(d_0+1)
   +d_0(2+2\log(t/d_0)+\log D)<t.
$$
Indeed the first term is at most $3\cdot10^9 sB\log B$ and the last is at most $3\cdot10^{13}sB\log B$ for large $k$. Here the truncation at $d_0$ is essential. Counting all $t$-subsets inside the exceptional classes would cost too much.

Keep each block independently with probability $e^{-t}/2$. In each kept block remove vertices having any kept bad partner. Conditional on its own block being kept, each vertex has survival probability at least $1/2$ by a union bound. If the old family had size $N_j$, some choice therefore leaves
$$
 N_{j+1}\ge \tfrac14 e^{-t}\binom{(j+1)t}{t}N_j
$$
vertices. Every remaining pair of blocks admits one of the two game strategies.

Colour a cross edge by any hit of the fixed strategy for its block pair. The earlier time of the hit colour is now one, so the requirement on histories persists. All cross edges in a colour $i$ go between blocks containing $i$ and blocks omitting it. A monochromatic triangle using a cross edge would therefore have to have an internal edge of colour $i$ in a block omitting $i$. The common outside vertex must guess $i$ on both old histories. They agree before the earlier arrival, so its hit there spends the same guess on both paths and rules out the later hit. Internal triangles are excluded by induction.

Finally $\binom{(j+1)t}{t}\ge(j+1)^t$, and multiplication gives $N_s\ge (s!)^t(e^{-t}/4)^{s-1}\ge(s/e^4)^{st}$. Since $0\le k-st<s$ and $s\log k=o(k)$, the loss in passing to exponent $k$ is absorbed by an absolute factor in the base. This proves the theorem.

## Background

The missing palette construction is due to [OpenAI, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), also discussed by [Morris, Sections 3 and 4](https://www.erdosproblems.com/static/183-Morris.pdf). The [history method](https://github.com/1337isnot1337/solved-conjectures/blob/ad484e8d59527699f919badc5716c4967508c79d/research/erdos-554-odd-cycle-ratios/triangle.md) permits guesses using earlier observed classes. The previous [research step](https://github.com/1337isnot1337/solved-conjectures/commit/dae51f8493b2f3cba0df7d97f1b62c44809cec40) includes references for the intervening estimates. Here we use a list of unsuccessful schedules to select prediction windows, and count trees in which a time can be predicted using any one of many disjoint bins. The argument concerns an adaptive game. It gives no assertion for hat guessing without prefix observations.
