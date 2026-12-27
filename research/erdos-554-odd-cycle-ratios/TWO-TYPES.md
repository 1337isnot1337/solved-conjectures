# Coordinating two kinds of guesses

For a graph $G$, write $R_k(G)$ for the least order forcing a monochromatic copy of $G$ in every edge-colouring of a complete graph with at most $k$ colours.

**Theorem.** For some absolute $c>0$ and all sufficiently large $k$,
$$
 R_k(K_3)\ \ge\ \left(\frac{c\sqrt{k}}{(\log k)^{5/4}}\right)^k .
$$

This continues the work on https://www.erdosproblems.com/554 . It reduces the logarithmic exponent from $3/2$ in the [all-histories proof](https://github.com/1337isnot1337/solved-conjectures/blob/12a544e0d229f1cc412a6a1cd1d0af9b78983907/research/erdos-554-odd-cycle-ratios/ALL-HISTORIES.md). The unrestricted comparison for five-cycles is still open.

We use the palette history construction and the tree lemma in [the earlier note](https://github.com/1337isnot1337/solved-conjectures/blob/8a146cf5377efcca9b66003734726df2d2ed42ba/research/erdos-554-odd-cycle-ratios/FAILURE-TREES.md). The missing palette method originates in [OpenAI, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf). The [first history argument](https://github.com/1337isnot1337/solved-conjectures/blob/ad484e8d59527699f919badc5716c4967508c79d/research/erdos-554-odd-cycle-ratios/triangle.md) introduced guesses based on earlier arrivals.

## 1. A choice between two strategies

On disjoint sets of symbols $A,D$ each of size $2m$, player X holds an assignment of arrival times $x\in[j]^A$ and player Y holds $y\in[j]^D$. Each guesses arrivals of the other's symbols, using its own complete input and the other's arrivals strictly before the time being guessed. Names can be submitted in batches. No symbol can be guessed twice along any path. A hit by either player suffices, and neither sees the other's guesses.

Split each alphabet into halves $A_0,A_1$ and $D_0,D_1$. Suppose the inputs on $m$ symbols have two types, numbered zero and one. Assume for each type $b$ that the following task can be accomplished.

* A player with an input $u$ of type $b$ on $m$ symbols makes fixed guesses for each symbol of an arbitrary input $v$ on $m$ other symbols.
* The holder of $v$ makes adaptive guesses on $u$, assuming type $b$. Together they guarantee a hit for every such pair.

We may stipulate that the adaptive rule obeys the spending restriction even if its assumption is false. For instance, pass on incompatible prefixes and never repeat a symbol.

Let $b_X,b_Y$ be the types on $A_0,D_0$. Each player uses the fixed guesses from its own type on the other's half numbered one. Player X uses its own half numbered one as $v$ to guess adaptively on $D_0$ assuming type $b_X$. Player Y likewise guesses on $A_0$ assuming type $1-b_Y$. If $b_X=b_Y$, the fixed guesses of Y and adaptive guesses of X work together. Otherwise the opposite pair works. The halves guessed on by any one player are disjoint.

## 2. Inputs with many substantial arrivals

Fix a large target $k$ and put
$$
B=\lceil6\log_2 k\rceil,\quad a=\lceil\sqrt B\rceil,\quad
s=\left\lfloor\frac{\sqrt k}{10^3 B^{5/4}}\right\rfloor,\quad
m=\lceil100s B^{3/2}\rceil .
$$
All other logs are natural. Take $1\le j<s$. In particular $k^{2/5}\le m\le k$ for large $k$.

Type zero means at least $B$ times each receive at least $a$ symbols. On this type the one-sided task of Section 1 follows immediately from Sections 1 and 2 of [the tree argument](https://github.com/1337isnot1337/solved-conjectures/blob/8a146cf5377efcca9b66003734726df2d2ed42ba/research/erdos-554-odd-cycle-ratios/FAILURE-TREES.md), since $m\ge 50sa\log k$. Briefly, the fixed guesses are indexed by the first $B$ such events with $a$ symbols each. A list defeating the adaptive player contains $n\ge k^3$ leaves of a tree with at most $k^{20an}$ possible encodings for each $n$. Uniform independent fixed guesses per summary avoid a prescribed input on all its leaves with probability at most $\exp(-mn/j)$. The union bound over trees and inputs excludes every failure.

## 3. A list for the other type

For type one, call an arrival class substantial if it contains at least $m/(4B)$ symbols and large if it contains at least $m/2$. The total size of nonsubstantial classes is at most
$$
B\frac{m}{4B}+ja < m/2 .
$$
Indeed fewer than $B$ times receive at least $a$ symbols, and the other times contribute at most $ja$. Consequently the first substantial class exists. If it is not large, there is a second substantial class.

Write
$$
L=\lceil4j\log k\rceil,\qquad K=\lfloor m^{3/5}\rfloor,\qquad H=100B .
$$
We need two indexed families of $H$-element sets of symbols. Each index includes its assigned time.

* At each time use $M_1=\lceil4m4^H\rceil$ indices in the first family. Every large set contains a member at that time. Any $\ell\le L$ distinct indices over all times have union of size at least $32\ell$.
* At each time use $M_2=\lceil4m(8B)^H\rceil$ indices in the second family. Every substantial set contains a member at that time. Any $\ell\le K$ distinct indices over all times have union of size at least $2B\ell$.

For existence, take all samples independently and uniformly. The containment probabilities for a single trial are at least $4^{-H}$ and $(8B)^{-H}$ respectively by sampling without replacement, since $H=o(m/B)$. Failure of any containment requirement costs at most $2j2^m e^{-4m}$ in probability.

For either family with $M$ indices per time, required ratio $r$ and limit $P$, the probability of an expansion failure is at most
$$
\sum_{\ell=1}^P [jM m^r (rP/m)^H]^\ell .
$$
Indeed a failing subfamily lies in some $r\ell$-element set, and all its samples must lie there. We have $32L/m=O(B^{-1/2})$ and $2BK/m=O(Bm^{-2/5})$, so these containing sets exist for large $k$. For the first family the bracket is at most
$$
5 k^{34}(128L/m)^H=o(1)
$$
since $B$ grows in proportion to $\log k$. For the second it is at most
$$
5jm^{2B+1}(16B^2 m^{-2/5})^{100B}=o(1).
$$
Thus both families exist simultaneously.

Summarize a type-one input as follows, using a fixed order for ties.

* If the first substantial class is large, record the first index of the first family at its time having its set inside that class.
* Otherwise record two indices of the second family, one from each of the first two substantial classes, always using the first contained set at the relevant time.

The holder of $v$ can determine the first index as soon as that arrival class has been observed, including which family was used. For an input known to be of type one, the rule does not depend on the future.

There are at most $N=jM_1+(jM_2)^2$ summaries. Assign an independent uniform word of fixed guesses on the $m$ symbols of $v$ to each. Some choice leaves fewer than $L$ missed summaries for every $v$. In fact the union bound is
$$
k^m N^L \exp(-mL/j)<1,
$$
because $mL/j\ge4m\log k$ and $L\log N=O(s\log k\cdot B\log B)=o(m\log k)$.

## 4. Using the list online

Fix $v$ and its list of missed summaries. For the two-index summaries group them by first index. Call a group heavy if it has more than $K$ members. There are fewer than $L/K\le K$ heavy groups for large $k$, as $L=O(m)$ and $K^2/m$ tends to infinity.

Make one initial request for every single-index summary and one for the first index of each heavy group. For each request take sixteen possible representatives of its set, disjoint over all initial requests. Indeed any subcollection of $p$ first-family requests and $q$ second-family requests has union at least
$$
\max(32p,2Bq)\ge16(p+q)
$$
for large $k$. This gives Hall's condition after taking sixteen copies of each request.

Separately, within each nonheavy group use Hall's theorem to choose $B$ representatives of each second index, disjoint within that group. The second indices are distinct within the group. Representatives may be shared between different groups and may overlap initial choices.

Independently pick one of the sixteen representatives for each initial request, uniformly. Any specified group of $B$ representatives of a second index has probability at most $16^{-B}$ of being covered entirely by these picks. If two of the $B$ are in one initial group of sixteen, or one belongs to none, the probability is zero. Otherwise it follows by independence. Since $L16^{-B}<1$, we can reserve the picks while leaving at least one unreserved representative of every second index in its group.

Guess each reserved symbol at the time of its initial request. This covers all single-index summaries and all heavy groups. As soon as the first substantial arrival identifies a nonheavy group on the list, also guess an unreserved representative for each second index of that group at its specified time. Those times come strictly later. No other nonheavy group is activated. The extra guesses cannot conflict with one another or any reservation. This completes the one-sided task for type one and hence the full two-player game.

## 5. Iteration

Use classes of size $t=\lfloor k/s\rfloor$. At stage $j$, vertices are ordered partitions of $jt$ colours into $j$ such classes. A colour on an edge must have different class indices at its ends, and both histories must agree strictly before the earlier index.

Start with a single vertex. At step $j<s$ greedily choose $t$-element first classes on $(j+1)t$ colours with pairwise differences of size at least $2m$ on each side. One choice excludes at most $k^{4m+1}\le e^t$ candidates including itself, by specifying both differences. Here $t\ge10^6sB^{5/2}-1$. Use a relabelled copy of the old colouring inside each chosen block, with its new first class removed from the palette.

Fix an order on each pair of distinct blocks $S,T$ and take $2m$ colours from each of $T\setminus S$ and $S\setminus T$. Apply Section 1 to their old arrival times in the respective blocks and colour every cross edge by a hit. This preserves the class-index requirement.

In any colour $i$ the cross edges are bipartite according to whether the new first class contains $i$. A triangle meeting several blocks would therefore have an internal edge in an old copy. At the outside vertex the same rule would have to guess $i$ on both old histories. These histories agree up to just before the earlier occurrence of $i$, so the successful guess there is spent on both paths. This rules out the later success. In particular the outside player's type assumption in Section 1 is fixed by its own input, even when it is incorrect on one or both histories.

There are at least $\binom{(j+1)t}{t}e^{-t}$ blocks at step $j$, with all continuations retained. Multiplication gives at least $(s!)^t e^{-t(s-1)}\ge(s/e^2)^{st}$ vertices. As $k-st<s$ and $s\log k=o(k)$, decreasing the absolute constant absorbs the loss in using only $st$ colours. This proves the theorem.
