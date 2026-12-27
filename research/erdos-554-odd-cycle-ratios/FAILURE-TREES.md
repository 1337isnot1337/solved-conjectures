# A smaller logarithmic loss for the multicolour triangle lower bound

This is a partial result toward the five-cycle case of [Erdős and Graham's question](https://www.erdosproblems.com/554), tracked at https://github.com/1337isnot1337/solved-conjectures/issues/1454 . Write $R_k(G)$ for the least order forcing a monochromatic copy of $G$ in any colouring with at most $k$ colours.

**Theorem.** There is an absolute $c>0$ such that for all sufficiently large $k$,
$$
R_k(K_3)\ \ge\ \left(\frac{c\sqrt k}{(\log k)^{9/4}}\right)^k .
$$

The [earlier palette history argument](https://github.com/1337isnot1337/solved-conjectures/blob/ad484e8d59527699f919badc5716c4967508c79d/research/erdos-554-odd-cycle-ratios/triangle.md) has logarithmic exponent three. It builds on [OpenAI, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf) and [Morris, Sections 3 and 4](https://www.erdosproblems.com/static/183-Morris.pdf). We use the same histories and the same rule for preventing triangles. The change is how we rule out a list of histories that defeats an adaptive strategy. Such a list contains the leaves of a tree with a short description. At a node with just one child, all symbols of the next event have already been guessed. This makes those nodes cheap to describe.

The improvement leaves open whether $R_k(C_5)/R_k(K_3)$ tends to zero. It does not apply to the ordinary simultaneous complete bipartite hat game.

## 1. A tree witnessing failure

Use the parameters
$$
B=\lceil6\log_2 k\rceil,\qquad a=\lceil\sqrt B\rceil.
$$
All logarithms without a subscript are natural. Use an alphabet of at most $k$ symbols and $j\le k$ times. A summary has $B$ events, each an ordered pair $(t,E)$ of a time and an $a$-element set of symbols. Times increase strictly. The sets within a summary are pairwise disjoint. At other times the observed set is empty.

A player receives a finite list of distinct summaries. One of them is hidden. Just before each observation the player may name one symbol never previously named on the current path, or pass. The player wins on a hit, meaning that the symbol belongs to the observed set. In particular one may use a different continuation after each observed history.

**Lemma.** If a list admits no strategy winning on all its members, it contains $L\ge k^3$ distinct summaries described by the leaves of a rooted ordered tree. For each fixed $L$, at most $k^{20aL}$ different such labelled trees are needed as possibilities.

Start at a state where no winning strategy exists. Keep the observed prefix, all summaries in the list extending it, and the set of spent symbols. Each step of the recursion goes from just after an event to just after the next event. Initially the prefix and spent set are empty.

* If the prefix already has $B$ events, make a leaf.
* Otherwise consider passing up to and including the next event. There is a possible next event $(t,E)$ after which the state is still losing with the same spent set. If every such state admitted a winning continuation, these continuations would combine with passing to give a winning strategy. Use this event for the first child.
* If $E$ is entirely spent, take only this child. Otherwise let $u$ be the least unspent symbol of $E$ in a fixed order. Consider the policy up to the next event that names $u$ at time $t$ if that time is reached, passing at all other times. There must be a next event $(t',E')$ on which this policy does not hit and after which the state is losing. Take that event for the second child. It differs from the first since the policy hits on the first. Add $u$ to the spent set for this child exactly when $t'\ge t$.

The recursion uses separate hypothetical plays. Both children are possible continuations of the same observed prefix, and the two outgoing labels at a fork differ. All leaves therefore give distinct elements of the original list. At a node with one child the event consumes $a$ distinct symbols from the set already spent, in the sense that none can occur at any later event on this path. At most $B$ symbols have been spent anywhere on the path, since only a fork can add a symbol and each step records an event. Thus there are at most $B/a$ single-child nodes on each path. Each path has $B$ steps and hence at least $B-B/a\ge B/2$ forks. This gives $L\ge 2^{B/2}\ge k^3$.

There are $L-1$ forks, and at most $(B/a)L\le aL$ single-child nodes by summing over paths. An ordered rooted tree of this size can be specified by the numbers of children in preorder, giving at most $3^{(a+2)L+1}$ possibilities. At each fork both outgoing labels together cost at most $k^{2(a+1)}$ possibilities. The spent sets are reconstructed from the earlier labels and the ordered choices of children. At a single-child node it therefore suffices to specify a time and a subset of at most $B$ known symbols. There are at most $k2^B\le k^8$ choices. Multiplication gives at most
$$
3^{(a+2)L+1} k^{2(a+1)(L-1)} k^{8aL}\ \le\ k^{20aL}
$$
for large $k$, as claimed.

## 2. Two-way guesses

Set
$$
s=\left\lfloor\frac{\sqrt k}{100 B^{5/4}}\right\rfloor,\qquad
t=\lfloor k/s\rfloor,\qquad d_0=\lceil50sa\log k\rceil.
$$

Suppose $1\le j<s$ and $A,D$ are disjoint sets of $d\ge d_0$ colours each, drawn from the $k$ colours. An input on one side gives the times in $[j]$ of the colours in $A$, and an input on the other side gives a vector $z\in[j]^D$. Require that on the first side at least $B$ times each contain at least $a$ colours of $A$. Record the first $B$ such times, with the least $a$ of the arriving colours of $A$ at each. This summary is observable online, including the empty observations.

For each possible summary $h$ independently choose a uniform word $f(h)\in[j]^D$. We claim that the words can be chosen so that, for every $z$, the list of summaries with $f(h)$ differing from $z$ in every position has a winning strategy in Section 1. Indeed for a fixed $z$ and a fixed witness tree with $L$ leaves, the chance that all its distinct leaves belong to this list is
$$
(1-1/j)^{dL}\le \exp(-dL/j)\le k^{-50aL}.
$$
There are at most $k^d$ vectors $z$. The probability of any failure is at most
$$
k^d\sum_{L\ge k^3} k^{20aL} k^{-50aL}<1,
$$
since $d\le k$. This counts only trees encoding valid distinct summaries.

Thus the first side, knowing its own summary, can guess the arrival time of each colour in $D$ by $f(h)$. Any match works. On the remaining pairs the second side, knowing $z$, uses one winning strategy for the whole missed list to guess an arriving colour in $A$. Each success in the summary is a true arrival. Neither strategy guesses any colour twice on a single path.

## 3. From guesses to a colouring

At stage $j$ a vertex is an ordered partition of $jt$ colours into $j$ classes of size $t$. Write $\tau_i$ for the class index of colour $i$. Maintain the property that the ends of every edge of colour $i$ have different values of $\tau_i$ and agree in all classes strictly before the smaller value. Start with one vertex at $j=1$.

To pass to $j+1$, on a palette of $(j+1)t$ colours use one block for each possible first class $S$ of size $t$. Its continuations are a copy of the old family relabelled by a single bijection onto the remaining palette. Section 4 will discard some blocks and vertices. Between two surviving blocks $S,T$, in a fixed order, take $A=T\setminus S$ and $D=S\setminus T$. The old histories of the two vertices give the inputs of Section 2. Use a successful guess as the edge colour. It lies in the symmetric difference, so the property of the times persists.

For any colour $i$, edges between blocks cross the partition according as the first class contains $i$ or does not. No triangle of that colour meets three blocks. If two vertices of such a triangle were in the same block, their edge would have colour $i$ in an old copy. The outside vertex must then have $i$ in its first class and must guess $i$ correctly on both old histories. Those histories agree strictly before the earlier arrival of $i$. The guess at that time, made before observing the class, is therefore spent on both paths, precluding the second success. Triangles within a block are excluded inductively.

## 4. Retaining enough vertices

At a step let $M=\binom{(j+1)t}{t}$ and let the old size be $N_j$. For a fixed vertex of block $S$ call a different block $T$ bad if $|T\setminus S|<d_0$, or if fewer than $B$ of the old classes of this vertex contain at least $a$ colours of $T\setminus S$. There are at most
$$
H=(100B)^t
$$
bad partners. Indeed the first condition gives at most $k^{2d_0+1}$ choices by specifying the two differences. In the second condition all but at most $sa$ elements of $T$ lie in $S$ and at most $B$ exceptional classes. Choosing the exceptional indices, the outside elements, and the remaining elements in turn gives at most
$$
k^{B+sa+2}\sum_{h=0}^t\binom{(B+1)t}{h}
\ \le\ k^{B+sa+2}(t+1)(e(B+1))^t .
$$
The parameter choices give $t\ge 10^4s B^{5/2}-1$, $a\le2\sqrt B$ and $\log k\le B$, so both powers of $k$ in these estimates are at most $e^t$ for large $k$. Their combined bound is at most $H$.

Independently keep each block with probability $1/(2H)$. In any kept block discard a vertex if one of its bad partners was kept. Conditional on keeping its own block, a vertex survives with probability at least one half. Some choice therefore gives $N_{j+1}\ge M N_j/(4H)$. The required conditions hold on either side of every surviving pair, so the colouring above is available.

Using $M\ge(j+1)^t$ and multiplying,
$$
N_s\ge\frac{(s!)^t}{(4H)^{s-1}}\ \ge\ \left(\frac{s}{400e B}\right)^{st}.
$$
The construction uses $st\le k$ colours. Since $k-st<s$ and $s\log k=o(k)$, replacing $st$ by $k$ in the exponent costs at most an absolute factor in the base. This proves the theorem.
