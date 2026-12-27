# A logarithm in the multicolour triangle lower bound

For a graph $G$, let $R_k(G)$ be the least order of a complete graph forcing a monochromatic copy of $G$ in every edge-colouring with at most $k$ colours.

**Theorem.** For some absolute $c>0$ and all sufficiently large $k$,
$$
 R_k(K_3)\ \ge\ \left(\frac{c\sqrt k}{\log k}\right)^k .
$$

The question at https://www.erdosproblems.com/554 asks whether $R_k(C_{2n+1})/R_k(K_3)\to0$ for every fixed $n\ge2$. The theorem improves the lower bound on the denominator. The case $n=2$ remains open. See https://github.com/1337isnot1337/solved-conjectures/issues/1454 .

## 1. The game

Use natural logarithms except where a base is indicated. Let
$$
B=\lceil6\log_2 k\rceil,\quad
s=\left\lfloor\frac{\sqrt k}{10^6 B}\right\rfloor,\quad
m=\lceil 10^9 s B\rceil .
$$
We work at sufficiently large $k$, so $k^{2/5}\le m\le k/2$. Fix $1\le j<s$.

Players X and Y have disjoint alphabets $A,D$, each with $2m$ symbols. Their inputs $x\in[j]^A$ and $y\in[j]^D$ specify the arrival time of every symbol. Each player knows its own entire input. At time $t$ it can name a set of symbols of the other alphabet using only that knowledge and the other input through time $t-1$. It then sees all symbols of the other input arriving at time $t$. A symbol may be named at most once along a path, even on a miss. A hit is a symbol named at its arrival time. Neither player sees the other's guesses.

**Game lemma.** There are deterministic rules guaranteeing at least one hit for every pair of inputs.

We will prove the lemma in Sections 2–6 and apply it to palettes in Section 7. Here is the main point of the proof. In a dispersed input there are many times when one can try to predict a symbol. We want different trials to use disjoint groups of symbols. An initial part of each input lets both players determine which symbols some preliminary guesses might consume. In the middle, each player uses its own history to choose a partition for predicting the other input. There are enough suitable partitions to arrange that at least one choice works. Once the middle of the other input is revealed, its choice can be reconstructed. This permits a final set of guesses coordinated with the earlier predictions. We include a tolerance of $B$ missed opportunities so the two uses of the alphabet do not conflict.

### Parts and times

Split each alphabet into halves of size $m$ indexed by $0,1$. An arrival class in a half is **large** if its size is at least $m/64$ and **medium** if its size is at least $m/(64 B)$. Large classes are medium. Call a half concentrated if it has a large class or at least two medium classes. An input is concentrated if one of its halves is concentrated. In that case its bit is the first such half in the order $0,1$. All other inputs are dispersed.

In each half the **sample** is the earliest $\lceil m/8\rceil$ symbols, with their times. Break ties in a fixed order. End the initial part of an input at the first time by which both halves have at least $\lceil m/8\rceil$ arrivals. Thus both samples are determined then. The players can observe this stopping rule on the other input. We specify below how dispersed inputs continue after that point.

## 2. A preliminary strategy for concentrated halves

Here we need a statement about two alphabets of size $m$ each. The holder of a concentrated half $u$ makes fixed guesses on all symbols of another half $v$. The holder of $v$ makes adaptive guesses on $u$ using just the sample from $v$ as its own information. We guarantee a hit either on the sample of $v$ or on $u$. Moreover the adaptive rule uses only symbols in a set of size at most
$$
 L=\lceil64 j\log k\rceil
$$
determined by the sample from $v$ before observing $u$. Even when $u$ is not concentrated this rule will obey the spending restriction.

### Families of sets

Put
$$
 H_1=100B,\quad H_2=\left\lceil\frac{100B}{\log B}\right\rceil,\quad
 r=\lfloor H_2/4\rfloor,\quad K=\lfloor m/B^{16}\rfloor .
$$
Choose two indexed families in the alphabet of $u$. Each index specifies a time as well as its set.

* At each time use $M_1=\lceil4m\,128^{H_1}\rceil$ sets of size $H_1$. Every large class at that time contains a whole indexed set. Any $\ell\le L$ distinct indices across all times have union of size at least $32\ell$.
* At each time use $M_2=\lceil4m(128B)^{H_2}\rceil$ sets of size $H_2$. Every medium class at that time contains a whole indexed set. Any $\ell\le K$ distinct indices across all times have union of size at least $r\ell$.

Take the two families independently, each set a uniform independent sample. Sampling without replacement gives a containment probability at least $128^{-H_1}$ or $(128B)^{-H_2}$ in a specified eligible class, since $H_1,H_2=o(m/B)$. The probability of failure of any required containment is at most $2j2^m e^{-4m}$.

For the first family a union bound over the indices and a containing set of size $32\ell$ gives failure probability at most
$$
 \sum_{\ell=1}^L [j M_1 m^{32}(32 L/m)^{H_1}]^\ell .
$$
The bracket is at most $5 k^{34}(4096 L/m)^{100B}=o(1)$ because $L/m\le65/10^9$. For the second family use $\binom{m}{r\ell}\le(em/(r\ell))^{r\ell}$ instead for the containing set. The failure probability is at most
$$
 \sum_{\ell=1}^{K}
 [jM_2 e^r(r\ell/m)^{H_2-r}]^\ell .
$$
Here $rK/m\le B^{-14}$ and the bracket is at most $5k^2 (128B e^{1/4} B^{-10})^{H_2}=o(1)$. These estimates prove existence.

### Summaries and fixed guesses

If the first medium class of $u$ is large, record one index of the first family at that time contained in the class. Otherwise there must be a second medium class. Record one index of the second family for each of the first two medium classes. Always choose the least eligible index in a fixed order. The first index and its kind are known on observing the first medium class.

Assign an independent uniform word of fixed guesses in $[j]^m$ to each possible summary. Put $N=jM_1+(jM_2)^2$, an upper bound on their number. For any sample from $v$, list the summaries with no hit on the sample. Some choice gives lists of size less than $L$ throughout. Indeed there are at most $(j+1)^m\le k^{2m}$ possible samples and the union bound for failure is
$$
 k^{2m} N^L \exp(-mL/(8j))<1.
$$
For large $k$, $\log N\le2000B$, $L\le65s\log k$, and $mL/(8j)\ge8m\log k$.

### The adaptive replies

Fix a sample and its list. Group the two-index summaries by first index. A group is heavy if it has more than $K$ members. There are fewer than $L/K\le K$ heavy groups for large $k$. Request one symbol for each single-index summary and for the first index of each heavy group. We can give each request sixteen possible representatives, all disjoint. Indeed any subcollection of $p$ first-family and $q$ second-family requests has union of size at least $\max(32p,rq)\ge16(p+q)$. Apply Hall's theorem to sixteen copies of each request.

Pack the nonheavy groups into bins of total size at most $K$ without splitting a group. There are at most $2L/K+2$ bins by filling in order and starting a new bin whenever the next group would not fit. Consecutive bins then have combined size greater than $K$. Within each bin give each distinct second index $r$ representatives, disjoint among the distinct indices of that bin, using Hall's theorem. Identical second indices in different groups of that bin share their representatives. These choices need not be disjoint across bins or from the initial groups of sixteen.

Independently reserve a uniform one of the sixteen possibilities per initial request. For any second index in a bin, the probability that all $r$ representatives are reserved is at most $16^{-r}$. The event is impossible if some representative has no initial group or two lie in the same group. Otherwise the event depends on $r$ independent choices. Each initial choice can affect at most $16(2L/K+2)$ such events by disjointness within a bin. Hence the symmetric Lovász local lemma applies, since
$$
 e\,16^{-r}\big(1+16r(2L/K+2)\big)<1
$$
for large $k$. Indeed $L/K=O(B^{16})$ while $r$ has order $B/\log B$. Fix successful reservations and also fix one remaining representative per second index per bin.

Guess the reserved symbols at the times of the initial requests. If the first medium arrival identifies a nonheavy group, activate that group alone and guess the designated remaining representatives for its second indices at their specified later times. Only one group can be activated. Within it the second indices are distinct. All guesses therefore respect the rule, even on an input outside the intended type. Every listed summary is hit. The entire set of symbols that could be guessed over all paths has size at most $L$, since each initial request accounts for at least one listed summary and each remaining representative accounts for at least one other summary. This proves the preliminary statement.

## 3. Inputs with at least one concentrated player

A concentrated player makes both fixed and adaptive guesses from Section 2. If X is concentrated with bit $b$, it guesses adaptively on $D_b$ using the sample of $A_b$, and uses the fixed word for $A_b$ on $D_{1-b}$. If Y is concentrated with bit $c$, it guesses adaptively on $A_{1-c}$ using the sample of $D_c$, and uses the fixed word for $D_c$ on $A_c$.

A dispersed player makes the adaptive guesses for **both** possible bits of the opponent. Thus dispersed X predicts $D_c$ from the sample of $A_c$ for each $c$, and dispersed Y predicts $A_b$ from the sample of $D_{1-b}$ for each $b$. A dispersed player reserves the entire set of possible symbols from each such rule for its exclusive use. Call these sets together $R_X\subseteq D$ and $R_Y\subseteq A$, respectively. Each occupies at most $L$ symbols per half and is determined by the player's own initial part. Use exactly these same rules to compute hypothetical reservation sets from any initial part, regardless of its eventual type.

If just one player is concentrated, its fixed guesses and the matching adaptive guesses of the dispersed player guarantee success. If both are concentrated and $b=c$, the adaptive guesses of X on $D_c$ and the fixed guesses of Y on $A_c$ work together. If $b\ne c$, the adaptive guesses of Y on $A_b$ and fixed guesses of X on $D_{1-b}$ work together.

All additional guesses described next are made only by dispersed players and avoid their reserved symbols.


## 4. Middle events and a choice of partitions

For an input, take the half that reached $\lceil m/8\rceil$ last, using half zero in a tie. Call this half $P$. End the middle part when $P$ first reaches $\lceil m/2\rceil$ arrivals. The middle part starts strictly after the initial part, and is empty if the two cutoffs coincide. Times after the middle part form the final part.

For a dispersed input, $P$ has fewer than $\lceil m/8\rceil+m/64$ arrivals through the initial part. It has fewer than $\lceil m/2\rceil+m/64$ through the middle part. In particular the middle is nonempty and there are at least $w=\lfloor m/4\rfloor$ symbols of $P$ in the final part even after deleting any $L$ symbols.

In the middle of $x$ use only arrivals in $P$ outside $R_Y$, also skipping any time when the original arrival class in $P$ is medium. For $y$ use $R_X$ instead. There is at most one medium class in each such half and it has fewer than $m/64$ symbols. At least $m/4$ symbols are therefore available in the middle, and each remaining time has fewer than $m/(64 B)$ available. We can find $B$ successive disjoint intervals of times with at least $m/(16B)$ available symbols in each. Greedily ending an interval at its first attainment uses fewer than $5m/(64B)$ symbols per interval.

A partition here means a map from an alphabet of $2m$ symbols to $[B]$. First seek the earliest available middle arrival of a symbol in group one, choosing the least such symbol at that time. Then, strictly later, seek one from group two, and so on. These are the recorded events. Say the partition is good if all $B$ events occur. This procedure is online given the excluded symbols. For a uniform random map, the probability of failure on any fixed sequence as above is at most
$$
 B\exp(-m/(16B^2))\le \exp(-m/(32B^2)).
$$
It suffices that interval $i$ contain a symbol of group $i$.

Put $b_*=\lceil1000 B^2\log k\rceil$ and $M=2^{3b_*}$. For each alphabet there is an indexed family of $M$ maps with fewer than $b_*$ bad indices on every such sequence. Indeed a sequence of available arrival sets on the whole calendar, with unused symbols omitted, has at most $(j+1)^{2m}\le k^{4m}$ possibilities. Independent sampling gives failure probability at most
$$
 k^{4m} M^{b_*}\exp(-m b_* /(32 B^2))<1,
$$
since $b_*^2=o(m\log k)$. This works for every allowed exclusion, already accounted for by the omission of symbols.

Take a zero-one matrix with $M$ rows and $M$ columns such that any $b_*$ rows have a common one in some column, and any $b_*$ columns a common zero in some row. Independent fair entries suffice by the bound $2M^{b_*}\exp(-M2^{-b_*})<1$. Smaller sets can be padded.

Use rows to index maps on $A$ and columns for maps on $D$. Once X has observed the initial part of $y$, it knows $R_Y$ under the dispersed rule. Thus from its own middle it can compute the bad rows for $x$. It chooses a column $c_X$ with a one in all those rows. Likewise Y chooses a row $r_Y$ with a zero in every bad column for $y$. In all these choices use fixed tie-breaking. Both maps cannot be bad, since that would require the entry $(r_Y,c_X)$ to be both one and zero.

In particular X knows $c_X$ before predicting the middle of $y$, and Y knows $r_Y$ before predicting the middle of $x$. Moreover once X has observed the middle of $y$, it can reconstruct $r_Y$ from that middle and its own initial part. The symmetric assertion holds for Y. These statements concern the two directed predictions separately. The two input cutoffs need not occur at the same times.

## 5. A table for the recorded events

Fix any partition into groups numbered $1,\ldots,B$. A complete record consists of $B$ events at strictly increasing times, the $i$-th naming a symbol in group $i$. Use the actual time and name for each event. There is a table assigning a word in $[j]^w$ to each such record with the following property.

For every $z\in[j]^w$ take the list of records whose assigned word agrees with $z$ in at most $B$ positions. There is an adaptive rule hitting every record on this list. It sees just the events as they occur. Between one event and the next, including the time of the next event, it may make at most one guess of a symbol from the next group. Thus it makes at most $B$ guesses altogether, including on incomplete records. A guess is a success only when it names the recorded symbol at its recorded time.

For the proof, suppose a list is losing. Pass until and through the next event. Some possible next event must leave a losing continuation. Otherwise the continuations combine to win. Now consider guessing that event's symbol at its time if reached, passing at all other times up to and including the next event. There must be a different possible next event on which this fails and which leaves a losing continuation. The two choices are possible from exactly the same prefix. No guess here can spend a symbol of a later group. Recursing gives a full ordered binary tree of depth $B$ with different child labels at each fork. Its $n=2^B$ leaves are distinct records on the list. There are at most $k^{4n}$ possible such trees because each of the fewer than $2n$ edge labels has at most $2mj\le k^2$ choices.

Choose independent uniform words for all records. On any fixed $z$ the number of agreements has mean $w/j\ge2B$. The probability of at most $B$ agreements is at most $\exp(-w/(8j))$ by the binomial lower-tail bound. The chance of some losing list is at most
$$
 k^{w+4n}\exp(-nw/(8j))<1,
$$
using $w\le k$, $n\ge k^6$ and $w/j\ge10^8 B$ for large $k$. This proves the property. Fix such a table and deterministic rules for every map. A rule may stop once a prefix is incompatible with its list. It also stops making guesses after the end of the middle, even if the record is incomplete.

## 6. Combining the predictions in the dispersed case

Suppose both players are dispersed. For each input take the alphabetically first $w$ symbols of $P$ not yet arrived at the end of the middle and outside the other player's reserved set. Keep them in alphabet order throughout. Denote their actual time vectors by $z_x,z_y$. The player holding an input can determine this vector once the other's initial part is known.

Consider the row $r_Y$ on $A$.

1. Y knows this row and $z_y$ as soon as it has seen the initial part of $x$. During the middle of $x$ it uses Section 5 for that row and $z_y$, computing each recorded event from the actual arrivals after seeing them. It makes at most $B$ guesses. In doing this it omits $R_Y$ from the available symbols. If a planned guess would use a reserved symbol, suppress it. On any compatible complete record that guess could not have hit, since all recorded symbols are available. Equivalently the strategy can be chosen for just the sublist with available symbols.
2. After seeing the middle of $y$, X can reconstruct $r_Y$, the exclusions $R_Y$ and the record of $x$ for this row. If that record is complete, X takes its table word and guesses the corresponding times of the chosen $w$ final symbols of $y$. Their identities and order are already known at this cutoff, since all unseen symbols in that half arrive in the final part. If a tabulated time is already past, skip it. If a symbol was spent by X's own middle predictions on $y$, skip it as well.

Use the same procedure with X and Y interchanged and column $c_X$ on $D$. Thus each player's guesses in addition to Section 3 are first at most $B$ middle guesses on the other input and then the table guesses on that input's final symbols. A middle prediction may accidentally spend a symbol whose actual arrival is in the final part. This is why we allowed $B$ agreements on the list.

If $r_Y$ is good for $x$, the record is complete. When its word has at most $B$ agreements with $z_y$, the middle guesses of Y succeed. With more agreements, the final guesses of X succeed because at most $B$ of them can have been spent, and no true agreement has a time before the final part. If $c_X$ is good for $y$, the symmetric argument gives a hit. At least one is good by Section 4.

For clarity about the information used, a player always runs its preliminary rules as prescribed by its own type. When dispersed it runs the additional rules assuming the opponent is dispersed, using the opponent's observed initial part for the hypothetical exclusions. It can pass on any inconsistent continuation, respect the reserved sets throughout, and skip every previously spent symbol. The guarantee when the assumption is false comes entirely from the preliminary rules. This proves the game lemma.

## 7. The Ramsey construction

Put $t=\lfloor k/s\rfloor$. At stage $j$ use ordered partitions of $jt$ colours into $j$ classes of size $t$ as vertices. Require every edge of colour $i$ to join two histories having different arrival times of $i$ and identical classes strictly before the earlier time. Begin at $j=1$ with one vertex.

On $(j+1)t$ colours greedily choose $t$-element first classes so each pair differs by at least $2m$ elements on each side. A choice excludes at most $k^{4m+1}\le e^t$ candidates, including itself, by specifying the differences. This uses $t\ge10^{12}sB^2-1$ and $\log k\le B$. In each block use the old colouring relabelled by a single bijection to the colours outside its new first class. Prepend the first class to the old histories.

For each pair of distinct blocks $S,T$ fix an order and take $2m$ symbols of $T\setminus S$ for $A$ and $2m$ of $S\setminus T$ for $D$. Apply the game lemma to the two old histories restricted to these symbols. Colour each cross edge by a hit, using fixed strategies for the whole pair of blocks. This preserves the requirement on earlier classes.

In any colour $i$ all cross edges go between blocks containing $i$ in their first class and blocks omitting it. Thus a monochromatic triangle spanning blocks must have an internal edge in an old copy. The common outside vertex would have to guess $i$ on both old histories. Since they agree strictly before the earlier arrival, a successful guess there is spent on both, preventing the later hit. Triangles within a block are excluded by induction.

Multiplication of the block counts gives at least
$$
 \prod_{j=1}^{s-1}\left(\binom{(j+1)t}{t}e^{-t}\right)
 \ \ge\ (s!)^t e^{-t(s-1)}
 \ \ge\ (s/e^2)^{st}
$$
vertices. We have $st\le k$, $k-st<s$ and $s\log k=o(k)$, so an absolute factor in the base absorbs the change of exponent. This proves the theorem.

## Background

The missing palette construction is from [OpenAI, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), also explained by [Morris, Sections 3 and 4](https://www.erdosproblems.com/static/183-Morris.pdf). The [history construction](https://github.com/1337isnot1337/solved-conjectures/blob/ad484e8d59527699f919badc5716c4967508c79d/research/erdos-554-odd-cycle-ratios/triangle.md) allowed adaptive guesses based on earlier arrivals. The preceding research notes introduced [counting trees of failures](https://github.com/1337isnot1337/solved-conjectures/commit/8a146cf5377efcca9b66003734726df2d2ed42ba), [representatives for simultaneous arrivals](https://github.com/1337isnot1337/solved-conjectures/commit/12a544e0d229f1cc412a6a1cd1d0af9b78983907) and [coordination by two types](https://github.com/1337isnot1337/solved-conjectures/commit/c7e1649ca00f1b7575c8bf922d52704c734d5102). This argument uses the additional information revealed at the initial and middle cutoffs. It gives no corresponding assertion for simultaneous hat guessing without prefix observations.
