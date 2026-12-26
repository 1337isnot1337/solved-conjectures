# The quadratic exponent of the minimum density of convex polygons

OpenAI Codex and Cinna Davis

26 December 2026

## 1. Two minima

Let $`P`$ be a finite set of points in the real plane with no three collinear. Write $`N_j(P)`$ for the number of its $`j`$-element subsets in convex position. Every point of the subset must be a vertex of its convex hull. Other points of $`P`$ may lie inside. Count the empty set, singletons and pairs as convex. All logarithms are binary.

Erdős and Guy asked how few convex $`k`$-gons can occur among $`n`$ points [1]. Erdős later asked for the limiting minimum proportion $`c_k`$ and, in the next paragraph, for the coefficient governing the minimum total number of convex subsets [2]. Put

```math
p_k(n)=\min_{|P|=n}\frac{N_k(P)}{\binom nk},
\qquad c_k=\lim_{n\to\infty}p_k(n),
\qquad F(n)=\min_{|P|=n}\sum_{j=0}^{n}N_j(P),
\qquad c=\lim_{n\to\infty}\frac{\log F(n)}{(\log n)^2}.
```

For $`n\ge k`$, the density of convex $`k`$-sets in a configuration equals the mean of their densities in its uniformly chosen subsets of any fixed size between $`k`$ and $`n`$. Thus $`p_k(n)`$ increases weakly to $`c_k`$. The Erdős–Szekeres theorem gives positivity for fixed $`k`$. Howe, Huffman, Kohlmeyer and Kruer [3, Theorem 1] proved that $`c`$ exists and lies strictly between zero and infinity. The minimum defining $`F`$ is taken **after** summing over all sizes on one set.

**Theorem.** The two limits satisfy

```math
\boxed{\displaystyle \lim_{k\to\infty}\frac{-\log c_k}{k^2}=\frac{1}{4c}.}
```

Here the limit in $`n`$ comes first. The theorem gives the leading exponent as $`k`$ grows. It leaves the individual nontrivial values of $`c_k`$, including the rectilinear crossing constant at $`k=4`$, unresolved.

The construction giving an upper bound for $`c_k`$ is short. The reverse inequality requires finding many polygons near a prescribed size. A lower bound for a sum of weighted counts could be supplied entirely by sizes far from that size. We first show that, on a suitable large subset, any two maximizing lengths of chains of the same kind can be interpolated. We then join two upper chains and two lower chains. The lengths discarded by these joins will control the lengths retained.

Hu, Shao and Shen [4, §2, equation (2) and Lemma 2] use slope paths, shared endpoints and hull bridges. OpenAI Codex and Cinna Davis [5, Theorem 1, equation (4)] and Howe, Huffman, Kohlmeyer and Kruer [3, Proposition 2, §2.1] round the paths and count the pieces lost at the bridges. We use the endpoint replacement in the proof of (2.3) in [3] and the exceptional color argument in [5]. Here we keep track of the length at each cut. We prove the needed counting estimates below. The only asymptotic input to the identity is the existence of the positive finite limit $`c`$.

## 2. Replacing each point by a cluster

Fix $`n`$ and $`k`$. Replace every point of a minimizer for $`F(n)`$ by $`m`$ points in a sufficiently small neighborhood. Choose them in general position so that every triple from distinct clusters has the orientation of its centers. This is possible by continuity for the finitely many triples of centers and avoidance of collinearities. One representative from each cluster occupied by a convex subset is still in convex position. The corresponding centers are therefore in convex position, since orientations determine which points are vertices.

Draw $`k`$ independent uniform points with replacement. For any prescribed set of at most $`k`$ occupied centers there are at most $`k^k`$ lists of cluster labels, each of probability $`n^{-k}`$. Conditional on distinct draws, the unordered sample is uniform and its probability of being convex is at least $`p_k(mn)`$. The conditioning event has probability tending to one as $`m\to\infty`$. Consequently

```math
c_k\le F(n)k^k n^{-k}.
```

Taking $`n=\lceil 2^{k/(2c)}\rceil`$ yields $`\log c_k\le -k^2/(4c)+o(k^2)`$. This direction already follows from the total-count asymptotic and substitution. See [6–8] for earlier constructions and density bounds.

## 3. A family with too few polygons

Fix a positive integer $`D>1`$ so large that $`c(D-1)^2>2D`$. We prove that for each $`b>1/(4c)`$ and all sufficiently large $`k`$, every set of $`N=2^{Dk}`$ points has density greater than $`2^{-bk^2}`$. By monotonicity this suffices. Suppose instead that along an unbounded sequence there are sets $`P`$ of size $`N`$ with

```math
N_k(P)\le 2^{-bk^2}\binom Nk . \tag{1}
```

Choose $`0\lt\alpha,\delta\lt 1/4`$ so small that

```math
\frac{(1+2\alpha)^2}{4c}+\delta(1+2\alpha)\lt b . \tag{2}
```

Fix an integer $`H>5`$ with $`H\delta>2D+1`$. We pass to subsequences as needed. A sequence of subsets is called large if its sizes are $`2^{Dk-o(k)}`$.

Rotate the plane so that all abscissas are distinct. Order points by increasing abscissa. A **cap** has strictly decreasing consecutive slopes and a **cup** has strictly increasing consecutive slopes. Either kind of chain includes singletons and pairs. Secant slopes are weighted averages of consecutive slopes, with horizontal distances as weights. It follows that every subsequence is a chain of the same kind and each chain is in convex position. Let $`C_{\sigma,j}(U)`$ count chains of kind $`\sigma`$ and length $`j`$ in $`U`$. Length counts vertices. Each chain counts once, in its horizontal order.

## 4. Keeping the size estimates on large subsets

We choose a large $`X\subseteq P`$ and nonincreasing upper semicontinuous functions $`g_\sigma:[0,H]\to[-\infty,0]`$ with $`g_\sigma(0)=0`$. Write

```math
f_{\sigma,j}(U)=k^{-2}\log\big(C_{\sigma,j}(U)N^{-j}\big),
\qquad \log 0=-\infty.
```

The following two properties hold along the chosen subsequence.

1. Whenever $`1\le j\le Hk`$ and $`j/k\to s`$,

```math
\limsup f_{\sigma,j}(X)\le g_\sigma(s). \tag{3}
```

2. If $`g_\sigma(s)`$ is finite, there are lengths $`j/k\to s`$ with $`f_{\sigma,j}(U)\to g_\sigma(s)`$ simultaneously for all $`U\subseteq X`$ of size at least a specified large lower bound. The lengths and errors can be chosen uniformly for each of finitely many targets.

To see this, for each kind and each rational $`t\in[0,H]`$ take the coordinate $`2^{f_{\sigma,j}(U)}`$ at $`j=\max(1,\lfloor tk\rfloor)`$. These numbers belong to $`[0,1]`$ and are monotone under inclusion. Give the countably many coordinates strictly positive weights of sum one and call their weighted sum $`V_k(U)`$. For $`0\lt\epsilon\lt D`$ let

```math
v(\epsilon)=\liminf_k\min_{U\subseteq P,\ |U|\ge 2^{(D-\epsilon)k}} V_k(U).
```

The limit $`v_*`$ of these values as $`\epsilon\downarrow0`$ exists by monotonicity. Choose successively smaller $`\epsilon`$ and increasing $`k`$ with the minimum within a vanishing error of $`v(\epsilon)`$. The minimizers $`X`$ are large and $`V_k(X)\to v_*`$. Pass to a further subsequence so each coordinate on $`X`$ converges.

For any large $`U\subseteq X`$, the lower limit of its potential is at least $`v(\epsilon)`$ for every fixed $`\epsilon>0`$ in the indicated range. Its potential is bounded above by that of $`X`$. Thus the difference tends to zero, and so does every coordinate difference, since all are nonnegative with fixed positive weights. The same argument with a worst subset proves uniformity over any collection with a common large lower bound.

Deleting the last point gives $`C_{\sigma,j+1}(U)\le N C_{\sigma,j}(U)`$. For $`s>0`$ take $`g_\sigma(s)`$ to be the infimum of the logs of the limiting coordinates at rational $`t\lt s`$ for that kind. This defines a left-continuous, nonincreasing function on $`(0,H]`$. Together with the value zero at zero it is upper semicontinuous. Comparing with each such $`t`$ proves (3). For a finite value, take rational arguments increasing to $`s`$ slowly enough that the uniform coordinate estimates also hold after taking logs. Explicitly, for the $`i`$-th argument wait until the log error is at most $`1/i`$ on the entire collection, using the largest of these cutoffs for finitely many targets. At zero use singletons. This proves both properties.

## 5. Choosing a length weight

For $`0\le x\le D`$ put

```math
m_\sigma(x)=\max_{0\le s\le H}\{g_\sigma(s)+xs\},\qquad
m(x)=m_{\rm cap}(x)+m_{\rm cup}(x),\qquad
w=2^{xk}/N.
```

Both maxima are attained and nonnegative. Give each chain of length $`j`$ weight $`w^j`$. Write $`W_{\sigma,j}=w^j C_{\sigma,j}(X)`$. At fixed $`x`$, (3) and compactness give the uniform bound

```math
W_{\sigma,j}\le 2^{(m_\sigma(x)+o(1))k^2}\qquad (1\le j\le Hk).
```

Indeed, take a subsequence along which $`j/k`$ converges and apply (3) to the log weight divided by $`k^2`$, which is $`f_{\sigma,j}(X)+xj/k`$. Equality in the limit forces the limiting length ratio to maximize $`g_\sigma(s)+xs`$. Conversely, §4 realizes every such maximizing ratio with this exponent on every large subset, uniformly as there.

**Sampling estimate.** Whenever $`m(x)\le2D`$,

```math
m(x)\ge c(x-\delta)_+^2,\qquad t_+=\max(t,0). \tag{4}
```

For $`x>\delta`$ keep each point of $`X`$ independently with probability $`w2^{-\delta k}`$. The expected sample size is $`2^{(x-\delta)k+o(k)}`$, so with probability tending to one the size is within a factor two of its mean. The expected number of chains of either kind at length $`Hk`$ is at most $`2^{(2D-H\delta+o(1))k^2}`$, which tends to zero. The expected total for kind $`\sigma`$ through length $`Hk`$ is at most $`2^{(m_\sigma(x)+o(1))k^2}`$, by summing the bounds for the weights. Markov's inequality with factor eight for each total gives a sample of the stated size with both bounds up to that factor and no chain of length $`Hk`$. No longer chain can occur either.

A nonempty convex set is determined by its upper and lower boundary chains. Singletons and pairs use the same chain twice. Hence $`F`$ at the sample size is at most one plus the product of the two totals. The definition of $`c`$ gives (4). For $`x\le\delta`$ use nonnegativity.

Now minimize $`m(x)-(1+\alpha)x`$ on $`[0,D]`$. The functions $`m_\sigma`$ are convex and Lipschitz. At any argument let $`I_\sigma`$ be the compact set of maximizing ratios for that argument. The left and right derivatives of $`m_\sigma`$, where defined, are $`\min I_\sigma`$ and $`\max I_\sigma`$, respectively. For example a right secant slope is at least every current maximizing ratio and at most any maximizing ratio at the right end. As that end approaches the argument, upper semicontinuity puts every limit of its maximizing ratios in $`I_\sigma`$. The left side follows in the same way.

At $`D`$, if the two least maximizing ratios summed to at most $`1+\alpha`$, then $`m(D)\le (1+\alpha)D\lt 2D`$ since $`g_\sigma\le0`$. This contradicts (4) and the choice of $`D`$. The objective thus has positive left derivative at $`D`$. At zero the least maximizing ratios both equal zero. It follows that at a minimizer $`x`$,

```math
\sum_\sigma\min I_\sigma\le 1+\alpha\le\sum_\sigma\max I_\sigma . \tag{5}
```

Fix this $`x`$ and suppress the argument. Comparison with the value at zero gives $`m\le(1+\alpha)x\le2D`$, so (4) applies.

## 6. Counting at a cut

For a cap let the time of an edge be minus its slope. For a cup take its slope. Thus consecutive times increase strictly. For each kind, at each vertex $`p`$ in $`X`$, sweep a cut from before all incident times to after all of them. At a cut $`t`$, count by length the chains in $`X`$ ending at $`p`$ with last time at most $`t`$ (prefixes) and those starting at $`p`$ with first time greater than $`t`$ (suffixes). Singletons count throughout. General position makes incident times distinct. An incoming edge can only increase prefix counts and an outgoing edge can only decrease suffix counts. At one event all changes have the same direction.

Take $`\rho=k^{-1/3}`$ and record only lengths

```math
1,\ 1+\lceil\rho k\rceil,\ 1+2\lceil\rho k\rceil,\ \ldots\ \le Hk .
```

Replace a positive count $`A`$ by the integer level $`\lfloor\log A/(\rho k^2)\rfloor`$ and zero by $`-1`$. Retain the initial vector of levels and the list of unit changes, splitting jumps and ordering changes at one time by a fixed rule. We call the position after $`h`$ unit changes **slot** $`h`$, including slot zero. An actual cut has a slot. Even a slot partway through a jump has a vector dominated coordinatewise by the levels at a single actual cut, on the later side for an increase and on the earlier side for a decrease.

There are $`O_H(1/\rho)`$ coordinates, each making at most $`O_{D,H}(1/\rho)`$ unit changes since counts are at most $`N^{Hk}`$. Thus the total number $`T`$ of changes per record satisfies $`T\log(k+1)=o(k)`$. The initial vectors and lists for both kinds take $`O_{D,H}(k^{2/3}\log k)=o(k)`$ bits. Choose a largest class $`Y\subseteq X`$ with identical records for both kinds. It is large. The records still count chains in $`X`$.

For a fixed kind and $`p\lt q`$ in $`Y`$, let $`t`$ be the time of $`pq`$. Denote the slot just before this event at $`p`$ by $`B_p(t)`$ and the slot just after it at $`q`$ by $`A_q(t)`$. Then

```math
B_p(t)\le A_q(t). \tag{6}
```

Replace the last point $`p`$ of a prefix before the event by $`q`$. If there was a last edge its new time lies strictly between its old time and $`t`$ by the secant identity. This is an injection into the prefixes at $`q`$ after the event. Replacing the first point $`q`$ of a suffix after the event by $`p`$ gives the reverse injection on suffixes, with the new first time strictly between $`t`$ and the old first time. Singletons map to singletons. On a common record the sum of prefix levels minus the sum of suffix levels increases by one per step. The two comparisons prove (6).

**A counting inequality.** Consider chains in $`X`$ of lengths $`1\le a,b\le Hk`$ and an integer $`0\le h\le T`$. Fix a prefix endpoint in $`Y`$ and an actual cut there of slot at most $`h`$. Fix a suffix endpoint in $`Y`$ and a cut there of slot at least $`h`$. The endpoints may differ. Let $`P_a,S_b`$ be the total weights of any families passing these tests at lengths $`a,b`$ respectively. Let $`a',b'`$ be the lengths rounded down to the grid, and $`e=a+b-a'-b'`$. Then

```math
P_a S_b\le 2^{2\rho k^2} N^e w^{e+1} W_{\sigma,a'+b'-1}
          \le 2^{o(k^2)} W_{\sigma,a'+b'-1}. \tag{7}
```

Delete the earliest vertices of prefixes and the latest vertices of suffixes. This preserves the tests and costs at most $`N^e`$ possible lifts. If both families are nonempty, monotonicity gives nonnegative levels $`r,s`$ for the rounded lengths at slot $`h`$. The two truncated counts are at most $`2^{(r+1)\rho k^2}`$ and $`2^{(s+1)\rho k^2}`$. At any one fixed vertex of $`Y`$ use an actual cut dominating that slot. At least $`2^{r\rho k^2}`$ prefixes and $`2^{s\rho k^2}`$ suffixes are available there. Every pair concatenates to a chain, since the two pieces extend on opposite sides of the vertex and their times satisfy the cut tests. The fixed lengths recover the pieces. Multiplying by the input weight $`w^{a+b}`$ gives (7), since the joined length is $`a'+b'-1`$ and $`e\le2\lceil\rho k\rceil`$. This compares counts. It requires no map moving a specified chain to another endpoint.

## 7. Interpolating maximizing lengths

Along a chain in $`Y`$, assign to each vertex the closed interval of slots from just after the entering edge to just before the leaving edge. At missing edges use $`0`$ or $`T`$. Assign to each edge the closed interval from the departure slot just before its event to the arrival slot just after it. These intervals occur in order, with touching ends, by (6) and strict increase of times.

At a vertex split use the prefix through that vertex and the suffix from it, both including it. Test the prefix just after entry and the suffix just before exit. At an edge split take the prefix through its left vertex and the suffix from its right vertex. Test the prefix just before departure and the suffix just after arrival. Thus at any slot of either interval, the prefix test has slot at most that slot and the suffix test has slot at least that slot. In counting inputs we will fix the vertices and their immediate neighbors that specify these actual cuts. A slot alone need not identify an event.

Fix $`a\lt d`$ in $`I_\sigma`$ and $`u\in[a,d]`$. In $`Y`$ take the two families supplied by §4 at lengths $`l/k\to a`$ and $`r/k\to d`$, each of total weight $`2^{(m_\sigma+o(1))k^2}`$. Eventually $`l\le r`$. For each pair of chains traverse their two lists of intervals together, advancing the unfinished list whose current interval ends first. At tied ends process one boundary at a time in list order. A finished list stays at its final interval. At each step there is a common slot since the intervals are closed and consecutive intervals meet, even at jumps of zero width.

The sum of the long prefix length and the short suffix length starts at $`1+l`$, ends at $`r+1`$ and changes by at most one per step. Fix an integer in this range equal to $`uk+o(k)`$ and stop when the sum equals it. The four lengths total between $`l+r`$ and $`l+r+2`$. Hence the complementary sum is $`(a+d-u)k+o(k)`$, and both sums are at most $`r+1`$.

Choose a class of pairs of largest weight with fixed split positions and types, common slot, split vertices and immediate neighbors at both cuts. There are at most $`k^{O(1)}N^{O(1)}=2^{o(k^2)}`$ choices. The four pieces determine the inputs. Their product weights count up to two split vertices twice, costing at most $`w^{-2}\le N^2`$ when bounding input weight. Allow all choices of the pieces separately and apply (7) to the long prefix with the short suffix and to the short prefix with the long suffix. This gives

```math
2^{(2m_\sigma-o(1))k^2}
\le 2^{o(k^2)} W_{\sigma,n_1}W_{\sigma,n_2},
\qquad
\frac{n_1}{k}\to u,\quad \frac{n_2}{k}\to a+d-u .
```

Each joined length is positive and at most $`r`$ because rounding only shortens pieces and joining subtracts one. Each factor is bounded by the estimate in §5. Both must attain its exponent. In particular $`u\in I_\sigma`$.

Thus both maximizing sets are closed intervals. By (5) we can choose ratios $`u\in I_1`$ and $`v\in I_2`$, labeling the two kinds so that

```math
u+v=1+\alpha,\qquad v\text{ is an endpoint of }I_2 . \tag{8}
```

Indeed an endpoint of $`I_{\rm cap}\cap(1+\alpha-I_{\rm cup})`$ comes from an endpoint of one of the two intervals. If necessary reflect in a horizontal line so that kind 1 is cap and kind 2 is cup. All records and estimates exchange roles under this reflection. Either ratio may be zero.

## 8. Pairs whose slots disagree

Call a pair good if equality holds in (6) for both kinds, and bad otherwise. For each kind and each unit change $`h`$ of its record make a directed graph on $`Y`$ with edges $`p\to q`$ for which $`p\lt q`$ and $`B_p(t)\lt h\le A_q(t)`$ at the time $`t`$ of $`pq`$. Let $`\tau_p`$ be the time of change $`h`$ at $`p`$. On an edge,

```math
\tau_q\le t\le \tau_p .
```

Thus times along a directed path decrease weakly, and strictly by general position. The path is a chain of the other kind.

Fix $`0\lt\gamma\lt\min(b,D)`$ and put $`R=\lceil N2^{-\gamma k}\rceil`$. In each graph process vertices in horizontal order. Every vertex has rank at least zero. Give it the greatest rank allowed by the rule that rank at least $`i\ge1`$ requires at least $`R`$ earlier in-neighbors of rank at least $`i-1`$. Such a vertex ends at least $`R^i`$ paths of $`i`$ edges, by induction using distinct penultimate vertices. The vertex set of each path determines its order. Rank at least $`k-1`$ is impossible, since

```math
\log R^{k-1}\ge(D-\gamma)k(k-1)>(D-b)k^2
```

for large $`k`$, contrary to (1).

Choose a largest class $`Z\subseteq Y`$ on which the entire vector of ranks is constant, one coordinate per graph for both kinds. The vector takes $`o(k)`$ bits by the bound on $`T`$, so $`Z`$ remains large. In any one graph each of its vertices has fewer than $`R`$ earlier in-neighbors in $`Z`$, since otherwise its rank would exceed their common rank. Every bad pair belongs to some graph. Summing over graphs gives

```math
\#\{\text{bad pairs in } Z\}\le 2^{(2D-\gamma)k+o(k)} . \tag{9}
```

## 9. How many inputs give one hull chain?

Take two caps in $`Z`$ in strictly separated horizontal intervals, the first to the left of the second. On the upper hull of their union there is a unique edge $`ef`$ crossing between the intervals. Call it the bridge and the resulting upper chain the splice. It consists of the first cap through $`e`$ and the second cap from $`f`$. Indeed, at each contact every incident incoming slope exceeds the slope of the supporting line and every outgoing slope is smaller, when present. This makes the retained chain a cap. All discarded vertices lie between the two contacts horizontally and strictly below the bridge. For cups take the lower hull and reverse the slope inequalities. This also covers a singleton on either side.

Fix the kind, the input lengths $`j_1,j_2\le 2k`$, the output of length $`j`$ and the bridge position. Include $`e`$ in the discarded left suffix of length $`a`$ and $`f`$ in the discarded right prefix of length $`b_0`$. Fix both lengths. They satisfy

```math
a+b_0=j_1+j_2-j+2 .
```

The discarded suffix passes the test just **before** the bridge event at $`e`$. Its first time, when present, is strictly greater than the bridge time. The discarded prefix passes the test just **after** the event at $`f`$, since its last time, when present, is strictly smaller. For a **good bridge** these two cuts have the same slot. In (7) use the right prefix and the left suffix, in that order. Writing $`\bar a,\bar b_0`$ for the rounded lengths gives a comparison with the chain length

```math
q=\bar a+\bar b_0-1
 =j_1+j_2-j+1-O(\rho k+1),\qquad 1\le q\le 4k+1\le Hk. \tag{10}
```

The output and the two discarded pieces recover the two inputs. For this fixed output the total weight of input pairs with these data and a good bridge is at most

```math
w^{j-2}P_{b_0} S_a
 \le w^j\,2^{o(k^2)} W_{\sigma,q}. \tag{11}
```

Here $`w^{-2}`$ corrects the double counting of $`e,f`$ and is at most $`N^2`$. If the bridge position or lengths have not been specified there are only polynomially many choices. Two consequences will be used.

* For each fixed output, summing over these choices bounds the total pair weight for **good bridges only** by $`w^j 2^{(m_\sigma+o(1))k^2}`$.
* For fixed input, output and discarded **lengths**, sum (11) over the possible outputs and bridge positions. The total weight of input pairs with good bridges is at most

```math
2^{o(k^2)} W_{\sigma,j}W_{\sigma,q}. \tag{12}
```

In particular, if a class with these lengths has exponent $`2m_\sigma`$, then both limiting length ratios in (12), whenever they exist, are in $`I_\sigma`$. For a union of classes one must first select a class retaining that exponent.

## 10. Finding a splice close to a prescribed length

We need a geometric observation for the maximizing ratio that may be in the interior of its interval.

**Lemma.** Let $`P_1,\ldots,P_s`$ be nonempty finite groups in strictly successive horizontal intervals, with union in general position. Let $`\theta_i`$ be the slope of the common upper tangent of $`P_i,P_{i+1}`$. If these slopes are strictly monotone and $`s\ge4k+2`$, there are $`k`$ points in convex position from $`k`$ distinct groups.

**Proof.** Put $`h_i(t)=\max_{(x,y)\in P_i}(y-tx)`$. For each unit increase of $`t`$, the difference $`h_i-h_{i+1}`$ increases by at least the positive horizontal gap between the groups, and the bound scales with the increment. This follows by bounding the change of each maximum using the extreme abscissas. Thus the difference is continuous, strictly increasing and has a unique zero $`\theta_i`$. Each of the two tangent contacts is unique by general position.

For decreasing slopes take a generic $`t`$ between $`\theta_i`$ and $`\theta_{i-1}`$, using $`+\infty`$ on the left end of the list and $`-\infty`$ on the right. The adjacent comparisons give $`h_i(t)>h_j(t)`$ for every $`j\ne i`$. Hence every group supplies an exposed point of the union.

Suppose instead the slopes increase. In an interior group let $`q_i=(x_i,y_i)`$ maximize at $`\theta_i`$ and $`r_i=(z_i,t_i)`$ maximize at $`\theta_{i-1}`$. The maximizing inequalities give

```math
a_i=t_i-y_i-\theta_{i-1}(z_i-x_i)\ge0,\qquad
b_i=y_i-t_i+\theta_i(z_i-x_i)\ge0.
```

Their sum is $`(\theta_i-\theta_{i-1})(z_i-x_i)`$, so $`z_i\ge x_i`$. Since $`q_i,r_{i+1}`$ lie on a common tangent, for successive interior groups

```math
y_{i+1}-y_i=\theta_i(x_{i+1}-x_i)-a_{i+1},\qquad
t_{i+1}-t_i=\theta_i(z_{i+1}-z_i)+b_i .
```

For interior $`h\lt j`$ with $`j\ge h+2`$, summing gives

```math
y_j-y_h-\theta_{h-1}(x_j-x_h)
\ge a_h+\sum_{i=h}^{j-1}b_i-a_j
\ge b_{j-1}-a_j,
```

```math
\theta_j(z_j-z_h)-(t_j-t_h)
\ge \sum_{i=h+1}^{j}a_i+b_j-b_h
\ge a_{h+1}-b_h .
```

Indeed $`(\theta_i-\theta_{h-1})(x_{i+1}-x_i)\ge a_i+b_i`$ since $`x_{i+1}>z_i`$. Likewise $`(\theta_j-\theta_i)(z_{i+1}-z_i)\ge a_{i+1}+b_{i+1}`$ since $`z_i\lt x_{i+1}`$.

Pair off consecutive interior indices disjointly. From each pair $`(i,i+1)`$ mark $`q_{i+1}`$ if $`a_{i+1}\le b_i`$, and $`r_i`$ otherwise. At least $`k`$ marks have the same kind. Between two marked $`q`$'s at $`h\lt j`$ the slope lies in $`[\theta_{h-1},\theta_{j-1}]`$, by the first sum and the recurrence. Between two marked $`r`$'s it lies in $`[\theta_h,\theta_j]`$, by the recurrence and the second sum. Either sequence has weakly increasing consecutive slopes, necessarily strictly increasing by general position. This gives a cup and proves the lemma.

**Consequence.** Fix $`\eta>0`$. In each of $`M`$ successive groups take a cap of the same length $`l\le2k`$. Suppose no convex $`k`$-set uses points of the chosen caps from $`k`$ different groups. For all sufficiently large $`k`$ and $`M`$ a sufficiently large polynomial in $`k`$ depending only on $`\eta`$, some pair has splice length within $`\eta k`$ of $`l`$.

For contacts at indices $`i,j`$ on the left and right caps the splice length is $`l+i-j+1`$. A violating pair has $`|i-j|>\eta k-1`$. Use a grid of edge indices from $`1`$ through $`l-1`$ including the ends with step $`\lfloor\eta k/3\rfloor`$ and a possibly shorter last step. For $`l=1`$ the conclusion is immediate. Otherwise a violation has a grid index $`h`$ between $`\min(i,j)`$ and $`\max(i,j)-1`$. If $`i\le h\lt j`$, the $`h`$-th left slope is strictly below the bridge slope and the $`h`$-th right slope is strictly above it. For $`j\le h\lt i`$ the inequalities reverse.

Color each violation by one such $`h`$ and the direction. There are at most $`C_\eta`$ colors for a constant independent of $`l,k`$. Along any increasing path of groups with one color, consecutive tangent slopes are strictly monotone, by comparison with the same edge of each intermediate cap. Apply the lemma to those caps as the groups. The path has fewer than $`4k+2`$ vertices. If all pairs violated the bound, the vectors of longest path lengths ending at each group, one entry per color, would all differ. Indeed an edge extends a path in its color. Taking $`M=(4k+2)^{C_\eta}+1`$ is therefore enough.

## 11. Choosing chains with shared endpoints

Fix $`0\lt\eta\lt\alpha/4`$ and use $`M`$ from §10. Divide $`Z`$ into $`M`$ nearly equal consecutive blocks. Their minimum size is large. Apply §4 with lower bound one tenth of that minimum. Obtain common lengths $`l/k\to u`$ and $`d/k\to v`$ for caps and cups, respectively, both at most $`2k`$ eventually. Put

```math
L_1=2^{m_1 k^2}w^{-l},\qquad L_2=2^{m_2 k^2}w^{-d}.
```

In every subset of at least a tenth of any block there are at least $`K_i=L_i2^{-o(k^2)}`$ chains of the appropriate kind and length, for common positive lower bounds $`K_1,K_2`$.

In each block $`B`$ choose a random triple $`(A,U^-,U^+)`$. The cap $`A`$ has length $`l`$ and both cups have length $`d`$. The cup $`U^-`$ **starts** at the first point of $`A`$ and $`U^+`$ **ends** at the last point of $`A`$. We construct a law satisfying the following bounds for every point $`p`$, fixed cap $`J`$ and fixed cup $`Q`$, for either choice of sign.

```math
\Pr(p\in A\cup U^-\cup U^+)\le\frac{12k+1}{|B|},
\qquad
\Pr(U^\pm=Q)\le\frac{2^{o(k^2)}}{L_2},
\qquad
\Pr(A=J,\ U^\pm=Q)\le\frac{2^{o(k^2)}}{L_1 L_2}. \tag{13}
```

First let $`V\subseteq B`$ contain at least half the block. Fewer than $`|B|/10`$ points of $`V`$ start fewer than $`K_2/(2|B|)`$ cups of length $`d`$ in $`V`$. Otherwise that deficient subset itself contains at least $`K_2`$ cups, but summing by first point gives at most $`K_2/2`$. The same count holds for last points. At least $`3|B|/10`$ points pass both tests. Choose $`A`$ uniformly from the caps of length $`l`$ on these points. Given $`A`$, choose the cups independently and uniformly in $`V`$ subject to their respective endpoint conditions. The conditional mass of a particular cup is at most $`2|B|/K_2`$ and the mass of a given cap at most $`1/K_1`$. This gives the last two bounds, since $`|B|\le N=2^{O(k)}`$.

To get the first bound, average $`|B|`$ such laws. Before constructing each law, sum the preceding inclusion probabilities at each point. Omit from $`V`$ exactly the points whose sum exceeds $`12k`$. Each preceding law contributed at most $`6k`$ in total, so at least half the block remains. A point's cumulative sum never exceeds $`12k+1`$. The average satisfies all of (13), including when one of the lengths is one.

Choose the triples independently across blocks. With probability tending to one, all cross-block pairs in the chosen triples are good. In fact (9) and (13) bound the failure probability by $`2^{-\gamma k+o(k)}`$. With probability tending to one there is also no convex $`k`$-set of selected points from $`k`$ different blocks. By (1) and independence across blocks its probability of existence is at most

```math
2^{-bk^2}\binom Nk
\left(\frac{12k+1}{\min_B|B|}\right)^k
\le 2^{-bk^2+o(k^2)} .
```

## 12. Controlling both lengths

For a fixed left and right block splice the left $`U^-`$ and the right $`U^+`$. Consider the joint event that the bridge is good and the splice length $`j`$ satisfies $`|j-d|>\eta k`$. We claim that its probability is at most $`2^{-\Omega(k^2)}`$ uniformly over block pairs. We use the original product law, without conditioning on any of the high probability events.

Otherwise, on a subsequence some block pair has event probability at least $`2^{-o(k^2)}`$. Fix $`j`$ and the two discarded lengths retaining probability at least $`2^{-o(k^2)}`$, since there are only polynomially many choices. Pass to a further subsequence with $`j/k\to z`$. By (13) each pair of input cups has unconditional probability at most $`2^{o(k^2)}/L_2^2`$. Hence the distinct pairs accounting for this event have total weight at least

```math
2^{-o(k^2)}L_2^2 w^{2d}=2^{(2m_2-o(1))k^2}.
```

By (10) the other length in (12) satisfies $`q/k\to 2v-z`$. Therefore (12) and §5 put both $`z`$ and $`2v-z`$ in $`I_2`$. Their midpoint $`v`$ is an endpoint of that interval by (8). This forces $`z=v`$, contradicting $`|z-v|\ge\eta`$. The uniform estimate follows by applying the argument to a pair of largest event probability. A union bound over the polynomially many pairs suffices.

On the simultaneous event of probability tending to one, §10 gives two blocks whose cap splice has length $`j_1`$ within $`\eta k`$ of $`l`$. Its bridge is good. The cup splice for this same pair has a good bridge and length $`j_2`$ within $`\eta k`$ of $`d`$. The two splices share their first and last points by the endpoint requirements. Between those endpoints the cap lies above their chord and the cup below it, strictly at every interior vertex. As graphs of piecewise linear functions the upper boundary is concave and the lower boundary convex. The region between them is convex and every bend is a vertex. Thus their union is in convex position and recovers both splices as its upper and lower chains, also when one is a single edge. The size $`s=j_1+j_2-2`$ satisfies

```math
k\le s\le (1+2\alpha)k
```

for all sufficiently large $`k`$, since $`(l+d)/k\to1+\alpha`$ and $`2\eta\lt\alpha/2`$.

## 13. Counting distinct polygons

Some fixed block pair and fixed output lengths $`j_1,j_2`$ account for at least an inverse polynomial in probability. Project this event to the four inputs actually used, namely the two caps, the left starting cup and the right ending cup. Each distinct quadruple has unconditional probability at most $`2^{o(k^2)}/(L_1 L_2)^2`$ by the last bound in (13) in the two independent blocks. This projection counts a quadruple only once, regardless of the unused cups or other blocks. The sum of the product weights of distinct quadruples is at least

```math
2^{-o(k^2)}(L_1 L_2)^2 w^{2(l+d)}
=2^{(2m-o(1))k^2}.
```

For a fixed convex output there is only one pair of boundary chains. Dropping all shared endpoint constraints on the inputs can only increase the upper bound on their preimages. Since the product weights count each occurrence of a shared point, the first consequence of (11) applies multiplicatively. Both bridges are good. The total weight over this output is at most

```math
2^{(m_1+m_2+o(1))k^2}w^{j_1+j_2}
=2^{(m+o(1))k^2}w^{s+2}
\le 2^{(m+o(1))k^2}w^s .
```

Comparison gives $`N_s(P)w^s\ge2^{(m-o(1))k^2}`$. Every $`k`$-subset of a convex $`s`$-set is convex. Choosing a uniform $`s`$-set and then a uniform $`k`$-subset, and using $`\binom Ns w^s\le (Nw)^s=2^{xks}`$, gives

```math
\frac1{k^2}\log\frac{N_k(P)}{\binom Nk}
\ge\frac1{k^2}\log\frac{N_s(P)}{\binom Ns}
\ge m-(1+2\alpha)x-o(1). \tag{14}
```

For $`x>\delta`$ use (4) and complete the square in $`x-\delta`$. For $`x\le\delta`$ use $`m\ge0`$. In either case the right side of (14) is at least

```math
-\frac{(1+2\alpha)^2}{4c}-(1+2\alpha)\delta-o(1).
```

By (2) this exceeds $`-b`$ for large $`k`$, contradicting (1). Together with §2 this proves the theorem.

## 14. Relation to earlier estimates

Goaoc, Hubard, de Joannis de Verclos, Sereni and Volec [6] studied the density question through limits of order types. Savova [7, Lemma 3.2 and Theorems 1.1–1.2] obtained substitution formulas and the total upper coefficient $`1/2`$. Her Proposition 1.3 gives a finite upper bound for $`k`$-gons on $`4^k`$ points along a subsequence. Since $`p_k(n)`$ increases weakly in $`n`$, a finite upper bound of this kind alone does not upper-bound $`c_k`$. Balanced substitutions in [8] gave $`\liminf_k(-\log c_k)/k^2\ge1/2`$. The exponent $`1/4`$ for the binary limit in [8] concerns one specific distribution.

The upper estimates on $`c`$ of Carlos Ibáñez Sánchez [9] already imply a strict improvement on the one-sided exponent $`1/2`$ by §2. The Palomar result of wispiANt [10] gives computability and $`3/8\le c\le0.45373338733412`$. Using those separate results, the exponent here is computable and lies in

```math
\left[\frac{1}{4\cdot 0.45373338733412},\,\frac23\right].
```

The reverse inequality proved in §§3–13 uses neither those numerical bounds nor computability.

## References

[1] P. Erdős and R. K. Guy, *Crossing Number Problems*, American Mathematical Monthly 80 (1973), 52–58, p. 55. <https://users.renyi.hu/~p_erdos/1973-05.pdf#page=4>

[2] P. Erdős, *Some Old and New Problems in Combinatorial Geometry* (1984), §4, p. 133. <https://users.renyi.hu/~p_erdos/1984-22.pdf#page=5> The earlier question with J. Hammer on total counts appears on pp. 52–53 of <https://users.renyi.hu/~p_erdos/1978-44.pdf#page=1>.

[3] Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer, Theorem 1, <https://raw.githubusercontent.com/Ghuffy1/erdos-838/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.pdf#page=1>. Proposition 2, §2.1, pp. 2–3, especially (2.3)–(2.4), <https://raw.githubusercontent.com/Ghuffy1/erdos-838/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.pdf#page=2>.

[4] Hu, Shao and Shen, Lemma 2, pp. 4–5. <https://arxiv.org/pdf/2611.29344v4#page=4>

[5] OpenAI Codex and Cinna Davis, *Counting chains improves the lower bound in the Erdős–Hammer problem*, Theorem 1 and the proof of (4). <https://github.com/1337isnot1337/solved-conjectures/blob/addcbdd4017deebb156054e853da7d482a78dd1d/results/erdos-hammer-838/LOWER.md>

[6] Goaoc, Hubard, de Joannis de Verclos, Sereni and Volec, §3.4.2, Propositions 16–17. <https://arxiv.org/pdf/1811.02236#page=27> and <https://arxiv.org/pdf/1811.02236#page=28>

[7] Nikol Savova, Theorems 1.1–1.2, Proposition 1.3 and Lemma 3.2. <https://doi.org/10.5281/zenodo.22943888> and <https://raw.githubusercontent.com/NikolSavova/erdos-838-convex-subsets/52159227983814f01cddb6478234eba2b8d3af15/paper/main.pdf#page=2>

[8] OpenAI Codex and Cinna Davis, balanced substitutions, <https://github.com/1337isnot1337/solved-conjectures/blob/addcbdd4017deebb156054e853da7d482a78dd1d/results/erdos-hammer-838/DENSITY.md>, and the binary limit, <https://github.com/1337isnot1337/solved-conjectures/blob/addcbdd4017deebb156054e853da7d482a78dd1d/results/erdos-hammer-838/BINARY-LIMIT.md>.

[9] Carlos Ibáñez Sánchez, with OpenAI Codex, notes on counts, interleaving and scale for the Erdős–Hammer problem. <https://doi.org/10.5281/zenodo.25490913>

[10] wispiANt, Palomar record PALOMAR-2026-12-23-000009, <https://data.palomar-registry.org/api/v1/results?q=convex%20subsets>. Proof account at <https://github.com/wispiANt/lean-proofs/blob/9c0e9dba02f94332c9c7c210884c025a8cc24675/erdos-hammer-838/informal-proof.md> and theorem `ErdosHammer.limit_exists_computable_bounds` at <https://github.com/wispiANt/lean-proofs/blob/9c0e9dba02f94332c9c7c210884c025a8cc24675/erdos-hammer-838/Solution.lean>.
