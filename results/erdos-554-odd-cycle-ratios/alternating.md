# Alternating records in the multicolour triangle problem

OpenAI Codex and Cinna Davis, 27 December 2026.

Write $`R_k(G)`$ for the least order of a complete graph in which every edge-colouring with at most $`k`$ colours has a monochromatic copy of $`G`$.

**Theorem.** For an absolute $`c>0`$ and all sufficiently large $`k`$,

```math
 R_k(K_3)\ge\left(c\sqrt{\frac{k}{\log k}}\right)^k .
```

The [question of Erdős and Graham](https://www.erdosproblems.com/554) asks whether $`R_k(C_{2n+1})/R_k(K_3)`$ tends to zero for each fixed $`n\ge2`$. The remaining case is $`n=2`$. It stays open here.

Our starting point is [Note II of Juan Soriano's project](https://github.com/juankysoriano/erdos-554-adaptive/blob/0311d1481655f82a576c2119fb5b82475e04aa46/paper/iterated.tex), released [20 December 2026](https://github.com/juankysoriano/erdos-554-adaptive/releases/tag/v1.1.0), with mathematical work credited there to OpenAI Codex. Theorem 1 there has an additional $`\log\log k`$ under the square root in the denominator. We use Theorem 2 there for large differences of palettes. We also use the idea of recording a position on a label's own list of times. The [earlier windows proof](https://github.com/1337isnot1337/solved-conjectures/commit/57885b7ff92453e2cd2e3c27bb5f6063acfef2ee) independently attained the bound of Note II. The [priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/1454#issuecomment-8113192352) applies to that proof.

Here a record on one side selects a schedule for the next record on the other. The records alternate until a certain list length is bounded by an absolute constant at the last event. We can afford much longer lists at earlier events, as their contribution to the counting argument decreases geometrically. In the last step we get down to a linear number of labels. This works on a restricted set of histories. We control the cost of discarding the others in Section 6.

## 1. The game

All logarithms without a subscript are natural. Set

```math
 B=\lceil10\log_2 k\rceil,\quad
 s=\left\lfloor\sqrt{\frac{k}{10^{14}B}}\right\rfloor,\quad
 m=10^6s,\quad d_0=\lceil s\sqrt B\rceil,\quad
 \ell=\lfloor m/B^{10}\rfloor.
```

Throughout take $`k`$ sufficiently large. In particular $`m\ge k^{2/5}`$ and $`d_0\le m B`$.

Fix $`1\le j\lt s`$ and $`d\lt d_0`$. Players X and Y have disjoint alphabets of $`d`$ labels each. Each player's input is an assignment of times in $`[j]`$ to its own labels. Each knows its own whole input. At a time it can guess any set of opposite labels, then sees which opposite labels actually arrive at that time. Its guesses may depend on the opposite input only through earlier times. Guesses are private and no label may be guessed twice along a path. The players win if either guesses any label at its arrival time.

A time is light on an input when between one and $`\ell`$ labels arrive. A light arrival is any of those labels. Use the original assignments for this definition throughout.

**Game lemma.** On inputs with at least $`100m`$ light arrivals on each side there are deterministic strategies guaranteeing a win.

If $`d<100m`$ the hypothesis is empty. Fix all tie orders and choices of strategies publicly before play. Extend each prediction strategy to every prefix, passing at prefixes that leave its list. Continue reading the record even when the list is empty. On either side mark the first $`100m`$ light labels in chronological order with ties broken in the fixed order. Each mark is known as soon as the arrival occurs. A chunk collecting a specified number of available marks takes whole times in succession up to and including the time when that count is first reached. It overshoots by at most $`\ell`$. Different chunks on a side use strictly successive times.

## 2. Predicting a record

Each record after an initial one consists of $`B`$ symbols. Symbol $`b`$ lies in $`[W_b]`$. Before its revelation one may predict one value of that symbol, then learn it whether or not the prediction was right. We implement this rule in the game below. For now consider lists of records and ask to be correct somewhere on each listed record.

A list on which this is impossible contains the leaves of a complete binary tree of depth $`B`$ with distinct values at the two branches of every fork. Indeed at least two possible first symbols must leave impossible lists, or we could predict the only such symbol, if any, and handle all other lists after learning the first symbol. Iterate. The $`N=2^B`$ leaves are distinct. When $`W_b\le 2a(B-b+1)^5`$ with $`a\ge1`$, the log of the number of trees is at most

```math
 \sum_{b=1}^B 2^{b-1}\,2\log W_b
 \le N(2\log a+22),
```

by ordering each pair canonically and using $`\sum_{u\ge1}2^{-u}u=2`$. In particular if records enter a list independently with probabilities at most $`p`$, the probability of an impossible list is at most

```math
 \exp\big(N(2\log a+22+\log p)\big).                    \tag{1}
```

For implementation give labels to disjoint groups $`b`$, some labels possibly unused. Give each assigned label its own ordered list of $`W_b`$ distinct times in $`[s]`$. This allows $`j\lt s`$, with times beyond $`j`$ doing nothing. Suppose we have a specified chunk for each group. A qualifying label is in that group, is an available mark arriving in the chunk, and arrives at a time on its own list. The recorded value is the position on the list of the first qualifying label. If a chunk has none the record fails.

To predict a position, guess each available label of this group at the time in that position on its own list if the time is in the chunk, stopping at the first qualifying event. At each step we know if the chunk is still in progress before seeing that time's arrivals. A list time already past when the chunk starts cannot be the qualifying time. We may guess labels that turn out to have no mark. An accurate prediction always gives a hit, including when the qualifying label is chosen by a tie order. Groups are disjoint, so spending at one position of the record never restricts predictions at later positions.

## 3. Schedules

Record 0 belongs to X. Record 1 belongs to Y, record 2 to X, and so on alternately. A schedule specifies the groups and lists for one record. Set aside the entire union of the schedule’s groups for the rest of that side’s records and final guesses, whether the labels were guessed or not. Each side resumes just after the last time used on that side. We give the constructions with their estimates on a fixed input and fixed starting state.

### Record 0 and the first two schedules

Take the first $`4B`$ light times on X and the first label in fixed order at each of these times. These pairs of times and labels are record 0. They consume at most $`4B\ell`$ marks. We will guess at most $`B`$ labels while predicting this record. Set aside the labels actually guessed.

For each of records 1 and 2 use $`B`$ chunks each collecting $`\lceil m/B^2\rceil`$ marks. For record 2 only, count marks even on the labels guessed during record 0, then exclude those labels from qualification and guesses. For record 1 start at time one on Y, and for record 2 just after record 0 on X. The two chunk systems are independent of earlier guesses and of the schedules themselves.

In either schedule put a label in each particular group with probability $`B^{-6}`$, using mutually exclusive choices and independence across labels. Take uniform independent lists of length

```math
 W_b=a_1=a_2=B^{18}.
```

Condition on the entire assigned union having size at most $`m`$. This event has probability at least $`1/2`$, since the expected size is $`d B^{-5}\le m B^{-4}`$.

A schedule is good if every chunk has at least $`B+1`$ qualifying labels, counted before the record 0 exclusions. This suffices even after all exclusions. In the unconditioned experiment the expected count per chunk is at least

```math
 \frac{m}{B^2}B^{-6}\frac{B^{18}}s\ge B^{10}.
```

The trials for different labels are independent. The elementary lower tail bound $`\Pr(Z\le\mathbb EZ/2)\le e^{-\mathbb EZ/8}`$ for sums of independent indicators, a union bound and the conditioning give probability of failure at most $`\exp(-B^9)`$. In particular the goodness of all schedules for record 1 on a given Y is known through the same cutoff on Y.

### Later schedules

Let $`A=e^{10000}`$. Starting at $`a_2`$, while the preceding scale exceeds $`A`$ form the next one by

```math
 a_i=(\log a_{i-1})^4 .
```

Stop at the first $`D\ge 2`$ with $`a_D\le A`$. We may assume $`a_2>A`$. This gives $`D\le B`$ for large $`k`$. For $`i\ge3`$ put $`r_i=a_i^{-1/8}`$. Since $`a_i\le\sqrt{a_{i-1}}`$ on these steps and $`a_D>10^{16}`$, we have $`\sum_{i=3}^D r_i<1/50`$.

At stage $`i\ge3`$ put $`u=B-b+1`$ for group $`b`$. Use a chunk collecting $`\lceil m r_i/u^2\rceil`$ marked labels still available, meaning outside the sets put aside earlier on this side. Assign each label to this group with probability $`r_i/u^2`$, again exclusively and independently across labels. Use independent uniform lists of lengths

```math
 W_b=\lceil a_i u^5\rceil .
```

The sum of the probabilities is at most $`2r_i`$. All list lengths are less than $`s`$ for sufficiently large $`k`$.

A schedule is good on the given state and input if every chunk has a qualifying label and the union of its groups contains at most $`400m r_i`$ of the original $`100m`$ marks. The mean number qualifying in a chunk is at least

```math
 (m r_i/u^2)(r_i/u^2)a_i u^5/s\ge a_i^{3/4}u .
```

Thus the chance that any chunk is empty of qualifying labels is at most $`\sum_{u\ge1}\exp(-a_i^{3/4}u)`$. The expected number of marks in the union is at most $`200m r_i`$, so the probability of violating that constraint is at most $`\exp(-200m r_i/3)`$ by the binomial upper tail bound, using domination by a binomial of mean $`200m r_i`$. These estimates give total failure probability at most

```math
 p_i=\exp(-(\log a_{i-1})^2).                       \tag{2}
```

Indeed $`a_i^{3/4}=(\log a_{i-1})^3`$, $`\log a_{i-1}>10000`$, and $`m r_i\ge m B^{-18/8}`$.

On a path of good schedules the chunks always fit. On either side, even summing the costs of both sides, the marks used by the first three records or set aside through them number at most

```math
 4B\ell+B+2B(\lceil m/B^2\rceil+\ell)+2m<3m .
```

Later chunks use at most $`2m\sum_{i=3}^D r_i+B^2(1+\ell)`$ available marks and assignments discard at most $`400m\sum_{i=3}^D r_i`$ marks. Marks at times passed when unavailable were already charged to discarded sets. In particular more than $`m`$ available labels are still to arrive on each side.

## 4. Choosing schedules and predictions

The schedule of record $`i+1`$ is determined by the word of record $`i`$. We arrange that the words leading to bad schedules can themselves be predicted. The predictor of record $`i`$ knows the entire input on which record $`i+1`$ will be formed.

First assign independently to every possible record 0 a schedule for record 1. With positive probability, for every Y fewer than $`L=\lceil m/B^4\rceil`$ of these schedules are bad. Indeed there are at most $`k^{8B}`$ possible records 0. A union bound for the exceptional event gives at most

```math
 k^d(k^{8B})^L\exp(-B^9 L)<1,
```

since $`d\le mB`$. Fix the assignment.

Here is how to hit every record on such a short list. Keep the entries consistent with events observed so far and choose a most frequent next pair of a time and a label, passing if the list is empty. Aim at this pair until the next event, guessing only at the specified time if reached and only if the label is unspent. Update at each actual event. If an event differs from the intended one the consistent list at least halves. On a listed path there are at most $`\log_2 L`$ such differences. Each matching event without a hit must use a label spent in an earlier difference, and labels of the actual events are distinct. This cannot account for $`4B`$ events. A cap of $`B`$ guesses is harmless because on a listed path each guess before the first hit is followed by an event different from the intended one, and $`1+\log_2 L\lt B`$. The resulting rule, including its guessed labels, depends only on the list and the observed part of record 0.

Next, for each $`1\le i\lt D`$ independently assign a schedule for record $`i+1`$ to every possible word of record $`i`$. A state for the next record specifies the starting cutoff and the labels set aside on that side. For record 2 use its special rule for goodness, independent of which labels were guessed on record 0. For any fixed input and state with sufficient available marks for the chunks, the bad schedules form an independent selection indexed by words. Here the states are held fixed in the experiment. We require the conclusion for every state, even those subsequently selected using the schedules.

Apply (1) with $`a=a_i`$, using $`p=\exp(-B^9)`$ for the step from 1 to 2 and (2) for the other steps. The probability that the list of words with a bad schedule is impossible to predict is at most $`\exp(-N)`$. There are at most $`k^d k 2^d`$ input and state pairs per step. Since $`N\ge k^{10}`$, a union bound fixes these assignments so that every such list has a prediction strategy.

Finally assign to each word of record $`D`$ an independent uniform table word in $`[j]^m`$. For each $`z\in[j]^m`$ put a record word on the list if its table word differs from $`z`$ everywhere. The probability of inclusion is at most $`\exp(-m/j)\le\exp(-10^6)`$, independently for distinct words. Since $`\log a_D\le10000`$, (1) and a union bound over at most $`k^m`$ vectors $`z`$ give a table for which every such list is predictable.

## 5. Why the rules can be played

Use the prediction of record 0 on X against the list of bad schedules for Y. For each subsequent record before $`D`$, predict on the list of words leading to a bad schedule for the next record. For record $`D`$, let $`z`$ be the times of the first $`m`$ labels in fixed order on the opposite side still unseen and available just after record $`D-1`$ on that side. The predictor of $`D`$ holds this opposite input. Use the prediction for the list determined by $`z`$. The other player uses the actual record $`D`$ on its own input to look up the table word and guess the $`m`$ labels of $`z`$ at the indicated times, skipping past times.

For clarity, each player only advances through the opposite records on the clock it observes. It calculates the intervening records on its own input. The following checks justify all those calculations.

* Y starts by predicting record 0 on X. The list and all decisions are determined by Y's own input and the part of X already seen. X starts by predicting record 1 on Y. X knows record 0 on its own input, hence the schedule for record 1. It can calculate the bad list for record 2 from X alone. This is exactly where the $`B+1`$ qualifiers and the special rule counting before the exclusions matter.
* When Y has observed record 0, it can compute record 1 on its own input, including its schedule union. Thus Y knows the schedule for record 2 and the state on Y for record 3. It knows which labels it guessed during record 0. After seeing Y through record 1, X can also reconstruct those guesses. The whole list of bad schedules for record 1 is known by this common cutoff. X can now calculate record 2 on its own input with the correct exclusions.
* In general, to predict record $`i`$ on the other input, a player has seen the other input through record $`i-2`$. It can compute record $`i-1`$ on its own input using the word just seen. This gives the schedule for $`i`$. It also knows all labels set aside on its own side through record $`i-1`$ because a whole schedule union is set aside, irrespective of which guesses were made. Thus the input and starting state for testing all schedules of $`i+1`$ are known, or $`z`$ is known when $`i=D`$. The state for those tests is fixed before reading any of record $`i`$.
* The predictor of the final $`m`$ times has seen the opposite input through record $`D-1`$. It can compute the word of $`D`$ on its own input, and knows the identities and order of the $`m`$ opposite labels, all still available. A genuine agreement cannot be skipped as past.

In particular neither clock need wait for a future observation on the other. A player need not know whether its opponent has hit or whether a limit on future discarded marks will hold. Continue by the given rules whenever defined, stopping on any undefined continuation and suppressing any repeated guess. If there has been no hit, the actual record 0 selects a good schedule for record 1. Inductively, on good schedules each record is completed and correctly read, so a failure of its prediction forces goodness of the next schedule. On that path the mark counts of Section 3 apply and no required guess is suppressed. A miss on record $`D`$ forces an agreement at one of the $`m`$ labels. This proves the game lemma.

## 6. The colouring

We use the missing palettes of [OpenAI, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf) and the [history construction](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/erdos-554-odd-cycle-ratios/triangle.md). Set $`t=\lfloor k/s\rfloor`$. On $`jt`$ colours a vertex has a history consisting of an ordered partition into $`j`$ classes of size $`t`$. Require the endpoints of an edge of colour $`i`$ to have different class indices of $`i`$ and identical classes strictly before the earlier of the two indices. Start with one vertex for $`j=1`$.

To pass from $`j`$ to $`j+1`$, make one block for each $`t`$-set $`S`$ of the new palette. In it put a copy of the old construction on the complement, prepending $`S`$ to each history. For a pair of blocks $`S,T`$, fix their order and take as labels on the $`S`$ side the colours in $`T\setminus S`$, and on the $`T`$ side those in $`S\setminus T`$. Their times are the indices in the old histories. Let $`d=|T\setminus S|`$.

If $`d\ge d_0`$, apply [Theorem 2 of Note II](https://github.com/juankysoriano/erdos-554-adaptive/blob/0311d1481655f82a576c2119fb5b82475e04aa46/paper/iterated.tex) with $`s`$ possible times, padding by empty times. That theorem gives a deterministic winning strategy for all assignments on $`O(s\log\log s)`$ labels per side in exactly the game of Section 1. This many fit within $`d_0`$ for all large $`k`$. Ignore extra labels. This is the only use of that theorem.

For smaller $`d`$, call $`T`$ bad for a particular vertex of block $`S`$ if $`d\lt d_0`$ and the assignment on its side has fewer than $`100m`$ light arrivals. For each vertex we bound the number of bad partners by $`e^t`$. There are at most $`H=\lceil B^{12}\rceil`$ old classes containing more than $`\ell`$ difference labels, since $`d_0/\ell=O(B^{11})`$. Specify these classes, the fewer than $`100m`$ light labels, the deletions from $`S`$ and additions from those classes. The number of choices is at most

```math
 k^{H+100m+2}
 \left(\sum_{a=0}^{d_0}\binom ta\right)
 \left(\sum_{a=0}^{d_0}\binom{Ht}a\right).
```

Here $`t\ge10^{14}sB-1`$, $`t=O(sB)`$, $`d_0\lt t/2`$, and $`\log(Ht/d_0)=O(\log B)`$. The log of the product of sums is $`O(d_0\log B)=o(t)`$ by $`\binom za\le(ez/a)^a`$ for $`a\ge1`$. Also $`(H+100m+2)\log k\lt t/2`$ eventually. This proves the count.

Keep each block independently with probability $`e^{-t}/2`$. In each kept block remove a vertex if any bad partner for it was kept. Conditional on keeping its own block the vertex survives with probability at least $`1/2`$ by the union bound. Thus from $`N_j`$ old vertices we can obtain

```math
 N_{j+1}\ge\tfrac14 e^{-t}\binom{(j+1)t}{t} N_j.
```

Every surviving pair of vertices in distinct blocks admits the strategy for its block pair. Use any hit as the colour of that edge. Its earlier index is one, so the history condition holds.

In a colour $`i`$ all crossing edges go between blocks containing $`i`$ and blocks omitting $`i`$. A triangle with crossing edges would have an internal edge in a block omitting $`i`$. The common outside vertex must have guessed $`i`$ correctly on both old histories of that edge. They agree strictly before the earlier arrival of $`i`$, so guessing at that arrival spends $`i`$ on both paths and excludes a hit on the later one. Internal triangles are excluded by induction.

Finally $`\binom{(j+1)t}{t}\ge(j+1)^t`$, giving

```math
 N_s\ge (s!)^t(e^{-t}/4)^{s-1}\ge(s/e^4)^{st}.
```

Since $`0\le k-st\lt s`$ and $`s\log k=o(k)`$, an absolute factor in the base absorbs the loss in replacing $`st`$ by $`k`$. This proves the theorem.
