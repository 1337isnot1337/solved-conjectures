# Guessing on all palette histories

For a fixed graph $G$, let $R_k(G)$ be the least order of a complete graph whose every edge-colouring in at most $k$ colours contains a monochromatic copy of $G$.

**Theorem.** For some absolute $c>0$ and all sufficiently large $k$,
$$
R_k(K_3)\ \ge\ \left(\frac{c\sqrt{k}}{(\log k)^{3/2}}\right)^k .
$$

This is partial progress on https://www.erdosproblems.com/554 . The comparison $R_k(C_5)/R_k(K_3)\to0$ remains open. See https://github.com/1337isnot1337/solved-conjectures/issues/1454 .

The construction uses the missing palettes of [OpenAI, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), also explained by [Morris, Sections 3 and 4](https://www.erdosproblems.com/static/183-Morris.pdf), and the adaptive guesses in the [palette history argument](https://github.com/1337isnot1337/solved-conjectures/blob/ad484e8d59527699f919badc5716c4967508c79d/research/erdos-554-odd-cycle-ratios/triangle.md). That argument gave logarithmic exponent three. [Counting trees of failed guesses](https://github.com/1337isnot1337/solved-conjectures/blob/8a146cf5377efcca9b66003734726df2d2ed42ba/research/erdos-554-odd-cycle-ratios/FAILURE-TREES.md) gave $9/4$.

Here we cover even the inputs where most relevant colours arrive at very few times. Large sets of simultaneous arrivals contain small sets that we can specify in advance. Hall's theorem provides spare choices of guesses on a short list of these sets. This removes the need to discard vertices from an old copy of the construction.

## 1. The guessing statement

Put $B=\lceil16\log_2 k\rceil$. Other logarithms are natural. Suppose $1\le j\le k$ and
$$
10^5j B^2\le d\le k .
$$
Let $A,D$ be disjoint alphabets of size $d$. Consider two inputs $x\in[j]^A$ and $y\in[j]^D$, specifying an arrival time for each symbol.

The player holding $x$ makes a fixed guess for the time of each symbol in $D$. The player holding $y$ sees the sets of symbols of $A$ arriving, in order. Before seeing the set at any time, this player can name any number of previously unguessed symbols of $A$, with a hit if at least one arrives at that time. A symbol can be named at most once along a path. Neither player learns anything from the other's guesses.

**Claim.** There are deterministic strategies guaranteeing a hit on every input pair.

Set $L=\lceil 4j\log k\rceil$. The strategies will use two kinds of summaries for the first input.

## 2. Small sets in large arrival classes

At each of the $j$ times put
$$
M=\left\lceil 4d(2B)^B\right\rceil
$$
indexed $B$-element subsets of $A$. They can be chosen to have the following properties.

1. At each time, every subset of $A$ of size at least $d/B$ contains one of the indexed sets at that time.
2. For any $\ell$ distinct indices across all times, $1\le\ell\le L$, their sets have union of size at least $16\ell$. Here an index includes its time.

Choose the $jM$ sets independently and uniformly. For a fixed large set as in 1, the probability that one random set lies inside it is at least $(2B)^{-B}$ by sampling without replacement, since $d\ge2B^2$. The chance of some failure of 1 is at most $j2^d e^{-4d}$.

For 2, if $\ell$ indices fail, all the sets lie inside some $16\ell$-element set. Such a size is available because $L\le 5jB$. The failure probability is at most
$$
\sum_{\ell=1}^L\left[jM d^{16}(16L/d)^B\right]^\ell .
$$
Indeed we can specify the indices in at most $(jM)^\ell$ ways and the containing set in at most $d^{16\ell}$ ways. For any one of the independent samples the containment probability is at most $(16L/d)^B$. Since $jM\le5 k^2(2B)^B$, the bracket is at most
$$
5 k^{18}(160/10^5)^B,
$$
which tends to zero. Both failure probabilities sum to less than one for large $k$.

## 3. First guesses and the remaining list

If $x$ has fewer than $B$ nonempty times, some arrival class has size at least $d/B$. Take as its summary a single index at that time whose set lies in the class, breaking ties by a fixed order. Call this a summary of the first kind.

Otherwise record the first $B$ nonempty times and the least arriving symbol at each, for an order fixed on $A$. This is a summary of the second kind. Its $B$ recorded symbols are distinct. The sequence of observations, with empty observations at unrecorded times, is determined at each time by $x$ through that time.

There are at most $jM+(jd)^B\le k^{3B}$ summaries. Choose for each distinct summary $h$ an independent uniform word $f(h)\in[j]^D$. For each $y$ we want fewer than $L$ summaries whose word differs from $y$ everywhere. The union bound over $y$ and $L$ summaries gives failure probability at most
$$
k^{d+3BL}\exp(-dL/j)<1.
$$
Here $dL/j\ge4d\log k$ and $3BL\le15j B^2<d$. Fix a successful choice. On input $x$ the first player uses $f(h)$ for its summary. The second player knows the whole list of missed summaries from $y$ alone.

## 4. Covering the two kinds simultaneously

Fix such a list. For each first-kind summary in it find sixteen elements in its indexed set, with all these choices disjoint across summaries. This is Hall's theorem applied to sixteen copies of each index, by property 2 above.

From each group of sixteen choose one symbol, independently and uniformly. Reserve it for the time of its index. For any second-kind summary, the probability that at least $B/2$ of its symbols are reserved is at most
$$
2^B16^{-B/2}=2^{-B}.
$$
Indeed for any specified subset of $\lceil B/2\rceil$ symbols, simultaneous reservation is impossible if two are in the same group or one is outside the groups. Otherwise the choices are independent. Since $L2^{-B}<1$, we may fix reservations so each second-kind summary retains at least $q=\lfloor B/2\rfloor$ unreserved symbols.

Name the reserved symbols at their assigned times. At the same time, for second-kind summaries keep only the first $q$ recorded events on unreserved symbols. This filtered sequence can be read online by taking the least symbol at each of the first $B$ nonempty arrivals, skipping it if reserved, and stopping at $q$ retained events. Collapse duplicate filtered sequences. We show the list of these sequences is winnable with just one extra unreserved guess at a time.

Here is a short proof. Each sequence consists of $q$ singleton events at strictly increasing times, with different symbols. Suppose the list is losing. From a losing state pass until and through the next event. Some possible next event must leave a losing continuation, since otherwise the continuations combine to win. Put that event as the first child in a tree of losing states. If its symbol has already been spent by the extra guesses, take no other child. Otherwise consider the policy that names this symbol at the predicted time if reached, passing until then and up to the next event if it comes later. Since the state is losing, some different next event must evade this policy and leave a losing continuation. Put that event as a second child, updating the spent set precisely if the guess was made.

Stop after $q$ events. The leaves are distinct sequences since the labels at a fork differ. Every one-child step uses a distinct already spent symbol, and only a fork can add a symbol to the spent set, at most one. Thus every path has at least $q/2$ forks. There are at least $2^{q/2}> L$ leaves, which contradicts the list size.

Use this strategy on the filtered observations, passing if a prefix becomes incompatible with the filtered list. It avoids every reserved symbol on every path. The player need not decide which kind of input is arriving. The reserved guesses cover all first-kind summaries on the list, and the extra guesses cover all second-kind summaries on it. This proves the claim in Section 1.

## 5. Palette histories

Set
$$
s=\left\lfloor\frac{\sqrt{k}}{10^3B^{3/2}}\right\rfloor,\qquad
t=\lfloor k/s\rfloor,\qquad d_0=\lceil 10^5s B^2\rceil.
$$
A stage-$j$ vertex is an ordered partition of $jt$ colours into $j$ classes of size $t$. An edge of colour $i$ must join vertices with different times of $i$ and equal classes strictly before the earlier time. Start with one vertex at stage one.

At a step $j<s$, on $(j+1)t$ colours greedily choose first classes $S$ of size $t$ with $|S\setminus T|\ge d_0$ between any two chosen classes. Each chosen set excludes at most $k^{2d_0+1}\le e^t$ candidates, counting itself, by specifying the two differences. The estimate follows from $t\ge10^6sB^3-1$ and $\log k\le B$ for large $k$. Hence we obtain at least $\binom{(j+1)t}{t}e^{-t}$ blocks.

Inside each block $S$ use a copy of the previous colouring relabelled by one bijection onto the colours outside $S$. Prepend $S$ to each old history. Between distinct blocks $S,T$ in a fixed order use the guessing statement on $A=T\setminus S$ and $D=S\setminus T$, with times from the two old histories, respectively. Choose the colour of any hit. This preserves the requirement on edge colours because it comes from the symmetric difference.

In any colour $i$ all edges between blocks go from blocks containing $i$ in their first class to those omitting it. Thus a monochromatic triangle involving several blocks would need an internal edge of colour $i$. Its two old histories agree strictly before the earlier arrival of $i$. The common outside vertex would have to guess $i$ at that earlier arrival on one path, spending the guess then on both paths. It cannot succeed at the later arrival as well. Triangles inside blocks are excluded by induction.

The number of vertices after the last step is therefore at least
$$
\prod_{j=1}^{s-1}\left(\binom{(j+1)t}{t} e^{-t}\right)
\ \ge\ (s!)^t e^{-t(s-1)}\ \ge\ (s/e^2)^{st}.
$$
There are $st\le k$ colours, and $k-st<s$ with $s\log k=o(k)$. This proves the asserted bound after decreasing the absolute constant in the base.
