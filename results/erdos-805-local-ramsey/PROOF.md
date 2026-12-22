# Four-way merging for locally Ramsey graphs

**Upper bounds, 11 December 2026.** The [lower bound](LOWER.md) resolves the fixed-power question for [locally Ramsey graphs](README.md). This part treats constructions and the size of the largest homogeneous set. See the [source and scope notes](REVIEW.md). Lean [verifies](../../lean/Conjectures/LocRamUpper.lean) Theorems 1 and 2.

## Results

Write $`T=\lceil\log_2 n\rceil`$, $`L=\log_2 T`$. A graph is
$`(m,T)`$-locally Ramsey if every set of at least $m$ vertices contains
both a clique and an independent set of order $T$. Its homogeneous number
is $`h(G)=\max(\alpha(G),\omega(G))`$.

**Theorem 1.** There are $n$-vertex graphs that are $`(m,T)`$-locally Ramsey with

```math
\log_2 m\le \left(\frac{65}{24}+o(1)\right)L^2.
```

**Theorem 2.** Fix any $`\varepsilon>0`$. Uniformly over integers

```math
2^{(65/24+\varepsilon)L^2}\le m\le n,
```

the minimum possible homogeneous number of an $`(m,T)`$-locally Ramsey
graph on $n$ vertices has order

```math
\Theta_\varepsilon\left(\frac{T^2}{\log_2 m}\right).
```

Thus even for $`m=2^{C L^2}`$ rounded up, with fixed $`C>65/24`$, one
can require both kinds of local witness and keep **both** global orders
$`O_C(T^2/L^2)`$. The one-sided lower bound of
[Alon and Sudakov, Theorem 2.2](https://arxiv.org/pdf/0706.4099#page=2)
already forces this order. We give the short lower bound at the end.

We use the binary tree and rare changes of colour from
[Balogh, Bucić, Luo and Methuku (BBLM), Theorem 1](https://github.com/methuku-git-hub/locally-ramsey-lean/tree/c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9).
Their upper coefficient is $`9/2`$. We save on the cost of specifying
cliques by sampling witnesses to matchings. This permits a four-way
merge with a smaller total cost. To control global homogeneous sets, we
add independent noise and change how we merge near the top of the
recursion. All estimates below are for sufficiently large $T$.

## 1. The random graph

The vertices are the $`2^T`$ leaves of a binary tree of depth $T$.
At depth $j$ the branches are the sets of leaves with a given prefix of
length $j$. Start all pairs of leaves in one colour. At each depth
$`j=1,\ldots,T`$, independently for each unordered pair of distinct
branches at this depth, toss a coin of probability

```math
p=T^{-2}L^{-6}.
```

On success reverse every edge colour between the two branches. All
coins are independent. Call the resulting colouring the base colouring.
Finally, independently for each pair of leaves, reverse its base colour
with probability $w$, where $`0\le w\le1/2`$. Red edges of the final
colouring define the graph. Results pass to any $n$ leaves.

Here is the independence observation we will use twice. Fix a depth and
distinct branches at that depth, and condition on every earlier coin.
All edges between two specified branches have a common colour just
before the toss at this depth. Their chance to be in a prescribed colour
immediately after it is at least $p$. From this depth on, the collections
of cross-edge coins used by different unordered branch pairs are
disjoint, even for pairs sharing a branch. A particular cross edge is
changed at a later depth or in the final noise step with probability at
most $`Tp+w`$ by the union bound. We do not assume independence of
edges **within** a branch pair.

## 2. A four-clique probability estimate

If edges on $q$ vertices are independent and each is present with
probability at least $u$, the chance of no four-clique is at most

```math
\exp\left[-c\min\{q^2u,q^3u^3,q^4u^6\}\right]
```

for $`q\ge4`$ and an absolute $`c>0`$. We include the argument to
specify the needed form of Janson's inequality.

By coupling we can take all probabilities equal to $u$. Let $E_i$ be
the four-clique events in any order, $`\mu=\sum_i\Pr(E_i)`$, and
$`\Delta`$ the sum of joint probabilities over unordered pairs of
distinct events sharing an edge variable. Select each event independently
with probability $z$ and require both its selection and its occurrence.
The sum of these probabilities is $`z\mu`$, and the corresponding pair
sum is $`z^2\Delta`$.

Conditioning on the absence of earlier selected occurrences, the
conditional chance of a selected occurrence at $i$ is at least its
unconditional chance minus the sum of its joint probabilities with
earlier overlapping selected occurrences. Indeed, first condition on
the absence of earlier nonoverlapping ones, which leaves the chance at
$i$ unchanged and can only decrease each joint probability. This last
fact is the product-measure inequality for an increasing and a decreasing
event. It follows by induction on the number of bits, since their
conditional expectations vary in opposite directions in the last bit.
Now subtract the overlaps and divide by the remaining conditioning
probability, at most one. A zero conditioning probability already gives
the desired conclusion.

Multiplying the conditional failure probabilities gives at most
$`\exp(-z\mu+z^2\Delta)`$. No four-clique implies no selected occurrence.
Taking $`z=\min(1,\mu/(2\Delta))`$, with $`z=1`$ if $`\Delta=0`$,
proves the estimate since

```math
\mu=\binom q4 u^6,\qquad
\Delta=O(q^6u^{11}+q^5u^9).
```

The terms are for intersections of size two and three. The case $`u=0`$
is immediate.

## 3. Detecting obstructions on short lists

For this step take $`w\le L^3/T`$ and $`2\le s\le T/L^{10}`$. Write

```math
a=\left\lceil\frac{(1+1/L)s}{4}\right\rceil,\quad
\delta=\frac1{100L},\quad
h=\left\lceil 2L^2\sqrt a\right\rceil,\quad
q=\left\lceil T^{13/3}a^{1/6}L^{20}\right\rceil.
```

In particular $`1\le a\lt s`$ and $`q\le T^5`$ eventually. We will
prove the following simultaneous assertion with probability tending
to one, for all such integers $s$, both colours and all depths.

**Four-way merge.** If $q$ distinct branches at the same depth each
contain a specified final clique of order $a$ in the chosen colour,
some four of those cliques have a union containing an $s$-clique in
that colour. A blue clique means an independent set of the graph.

First fix nonempty lists of at most $h$ leaves in the $q$ branches,
one list per branch. Join two indices when **all** cross edges of
their lists have the chosen final colour. Given the earlier coins, the
edges of this index graph are independent by Section 1. Each has
probability at least

```math
p(1-h^2(Tp+w))\ge p/2,
```

since $`h^2=O(aL^4)`$. A list of leaves specifies its branch, so the
number of choices at this depth is at most $`(h\,2^{Th})^q`$. By
Section 2 the probability that any such choice has no four-clique tends
to zero, even after summing over the depths, orders and colours.
Indeed, each of

```math
qp,\qquad q^2p^3,\qquad q^3p^6
```

divided by $`Th`$ tends uniformly to infinity. For the last one we
have $`q^3p^6\ge T\sqrt a\,L^{24}`$. For the first two use
$`q\ge T^{13/3}L^{20}`$ and $`h=O(\sqrt T L^2)`$.
The bound conditional on earlier coins is uniform and hence also
holds unconditionally.

Now fix any proposed $q$ cliques, **after** the graph is known.
For each pair with a matching of at least $`\delta a`$ wrong-colour
cross edges, fix one such matching. There are nonempty sublists of
at most $h$ vertices per clique detecting all these matchings, in the
sense of containing the two ends of at least one edge of each.
To see this, include vertices independently with probability
$`z=\min(1,L^2/\sqrt a)`$. If $`z=1`$, take the entire cliques.
Otherwise the probability of missing a specified matching is at most

```math
(1-z^2)^{\delta a}\le \exp(-L^3/100).
```

Here the edges have disjoint endpoints. Each list has mean length
$`L^2\sqrt a`$ and has probability at most
$`2\exp(-L^2\sqrt a/3)`$ of being empty or too long, by the binomial
tail bound. The sum of these errors over all lists and matchings is
less than one.

Apply the simultaneous list assertion to these particular sublists.
For the four indices it supplies, each of the six full cross graphs of
wrong edges has matching number less than $`\delta a`$. Delete both
ends of a maximal matching for each pair. The deleted vertices meet
all wrong cross edges. At least

```math
4a-12\delta a\ge s
```

vertices remain in the desired colour. This proves the merge. The
existence of detecting sublists is a deterministic implication for
each proposed configuration. No probability estimate here conditions
on a clique chosen from the final graph.

## 4. Merging in the presence of stronger noise

This step works for every $`0\le w\le1/2`$ and $`2\le s\le T`$.
Put $`a=\lceil s/2\rceil`$, $`b=(1-w)^a`$ and $`q=T^5`$.

**Base pairs.** With probability tending to one, for any $q$ distinct
branches at one depth and any nonempty sets in them, some pair of sets
has at most a $`1/(32T)`$ fraction of wrong base colours between them,
for a prescribed colour. This holds simultaneously for all depths,
sets and either colour.

For a proof use lists of $`h=\lceil T L^2\rceil`$ leaves with
repetition allowed, and test only the $h$ corresponding pairs of
positions between two lists. The conditional probability of a pair
having all positions correct in the base colouring is at least
$`p(1-hTp)\ge p/2`$. These events are independent over branch pairs.
The failure probability for some choice of lists at the given depth
is at most

```math
2^{Thq}\exp\left(-p\binom q2/2\right),
```

which tends to zero even after the depth and colour sums, since
$`qp/(Th)\to\infty`$. If all pairs of some sets had wrong fraction
greater than $`1/(32T)`$, drawing each list independently and
uniformly with replacement from its set would miss all wrong edges
on a given pair with probability at most $`\exp(-h/(32T))`$.
Summing over pairs gives less than one. Such lists would contradict
the simultaneous assertion.

**Surviving neighbours.** Given any base colouring, with probability
tending to one the following holds simultaneously for both colours
and all orders $a$ as above. Write $`D=\lceil T^2/b\rceil`$.
For any disjoint $a$-sets $`A_1,\ldots,A_D`$ outside a set $Y$ with
$`H=|Y|\ge16T^4/b`$, suppose that each $`A_i`$ has at least $`H/2`$
common neighbours of the chosen base colour in $Y$. Some $`A_i`$
has at least $`bH/4`$ common neighbours in $Y$ in that colour after
the independent noise.

For fixed sets, each eligible neighbour survives independently with
probability $b$. The events for distinct indices use disjoint final
noise variables. The probability of failure is at most
$`\exp(-bHD/16)`$ by the lower binomial tail bound. The number of
choices is at most $`2^{T(aD+H)}`$. Since
$`bD\ge T^2`$ and $`bH\ge16T^4`$, the negative exponent dominates
the logarithm of this count by a factor tending to infinity uniformly.
Summing over $`H\le2^T`$, orders and colours still gives $`o(1)`$.

**Two-way merge.** Suppose every set of size at least $M_a$ contains
a final $a$-clique of the chosen colour. Set

```math
H=\lceil16T^4 M_a/b\rceil.
```

If $q$ branches at one depth each contain $H$ selected leaves, there
is a final $s$-clique of that colour among the selected leaves. Indeed,
take the two selected sets $X,Y$ supplied by the base-pair assertion.
Pack $`\lfloor H/(2a)\rfloor`$ disjoint final $a$-cliques into $X$
by repeatedly applying the assumption while at least $`H/2\ge M_a`$
vertices remain. At most $`H/(16T)`$ of these cliques can have fewer
than $`H/2`$ correct common base neighbours in $Y$. Each such failure
uses more than $`H/2`$ wrong edges and different cliques use distinct
edges, out of at most $`H^2/(32T)`$ wrong edges in total.
At least $`H/(4a)\ge D`$ good cliques remain. The surviving-neighbour
assertion applies to any $D$ of them. The resulting set of at least
$`bH/4\ge M_a`$ final common neighbours contains a final $a$-clique,
and the two cliques together have at least $s$ vertices.

The assertions were made uniform over sets before the choices of
$X$, $Y$ and the packed cliques. In particular the packing may use the
final colouring.

## 5. The recursion and its cost

Fix an outcome with the simultaneous assertions above, using Section 3
only if $`w\le L^3/T`$. Set $`M_1=1`$. For $`2\le s\le T`$ take the
following choices.

- When $`w\le L^3/T`$ and $`s\le T/L^{10}`$, use $a,q$ from Section 3
  and put $`H=M_a`$.
- Otherwise use $a,q,H$ from Section 4.

In either case let $`M_s=2TqH`$. By induction every set of at least
$M_s$ leaves has an $s$-clique of each colour. To check the step,
suppose $X$ misses one colour at order $s$. At each depth fewer than
$q$ branches have at least $H$ leaves of $X$, by the corresponding
merge for this colour and the induction hypothesis. If $`H=1`$,
count at depth $T$. If $`H>1`$ and $`|X|\ge H`$, follow the path of
each leaf of $X$ until its branch first contains fewer than $H$
members of $X$. This happens by depth $T$. Every stopping branch has
a parent containing at least $H$ such leaves. There are fewer than
$`2Tq`$ stopping branches, proving $`|X|\lt M_s`$. The case
$`|X|\lt H`$ is immediate.

Let $`\lambda=-\log_2(1-w)`$. We claim the uniform estimate

```math
\log_2 M_T\le \frac{65}{24} L^2+\lambda T+O(L\log_2 L)
\qquad (w\le L^3/T).
```

Indeed, in descending from $T$ to 1, the two-way steps form an initial
segment of length $`O(\log L)`$. Each costs $`\lambda a+O(L)`$ in
the binary logarithm, and their $a$ values sum to at most
$`T+O(\log L)`$ by rounded halving. Each four-way step costs at most

```math
\frac{16}{3}L+\frac16\log_2 s+O(\log L).
```

For clarity, the rounding in the four-way steps does not change the
quadratic coefficient. With $`\rho=(1+1/L)/4`$, the $i$-th order
starting at $`i=0`$ is at most
$`\rho^i T+1/(1-\rho)`$ until termination. There are at most
$`L/2+O(1)`$ steps because $`-\log_2\rho=2-O(1/L)`$ and each
remaining bounded order strictly decreases. The sum of their binary
logarithms is bounded by

```math
\sum_{0\le i\le L/2+O(1)}
  \left(\max(0,L-2i)+O(1)\right)
\le L^2/4+O(L).
```

Hence the quadratic coefficient is at most
$`(16/3)/2+(1/6)/4=65/24`$. Taking $`w=0`$ proves Theorem 1.

If $`w>L^3/T`$, all steps may instead use Section 4. Rounded halving
through at most $`L+1`$ steps then gives
$`\log_2 M_T\le\lambda T+O(L^2)`$.

## 6. The global orders

For $`0<w\le1/2`$, conditional on the base colouring, any fixed
$t$-set has probability at most $`2(1-w)^{\binom t2}`$ of being
homogeneous after noise. For $`t=\lceil 3T/\lambda\rceil`$ a union
bound gives probability at most
$`2^{1+Tt-\lambda\binom t2}=o(1)`$ of any such set, with the case
$`t>2^T`$ vacuous. All required events therefore hold simultaneously
for some choice of the colours.

Write $`x=\log_2 m`$ in the range of Theorem 2, put
$`c=65/24`$, and choose $`\lambda=\varepsilon x/(2(c+\varepsilon)T)`$,
so $`w=1-2^{-\lambda}`$ lies in $`(0,1/2)`$.
When $`w\le L^3/T`$, the bound in Section 5 gives

```math
\log_2 M_T\le cL^2+\frac{\varepsilon x}{2(c+\varepsilon)}
                 +O(L\log L)\le x.
```

When $`w>L^3/T`$, we have $`x\ge\lambda T>L^3`$ and the all-binary
estimate gives the same conclusion. The homogeneous number is
$`O_\varepsilon(T^2/x)`$ as required.

For the reverse bound, if $`m>\sqrt n`$, the elementary diagonal
Ramsey bound $`R(t,t)\le 4^t`$ already gives $`h(G)=\Omega(T)`$.
Otherwise consider any induced subgraph on $`N\ge m`$ vertices.
Since every $m$-set contains an independent $T$-set, double counting
gives at least $`\binom NT/\binom mT`$ independent $T$-sets.
For $`r=\lfloor T/2\rfloor`$, some independent $r$-set has at least

```math
\frac{\binom{N-r}{T-r}}{\binom mT}
```

independent extensions by $`T-r`$ vertices. If $B$ is its common
non-neighbourhood outside the set, this count is at most
$`\binom{|B|}{T-r}`$. Comparing the ratios of binomial coefficients
gives

```math
|B|\ge (N-r)\binom mT^{-1/(T-r)}\ge N/(2m^2).
```

Continue inside $B$ while there are at least $m$ vertices. The chosen
$r$-sets form one independent set. There are at least
$`\log(n/m)/\log(2m^2)`$ steps, giving
$`\Omega(T^2/x)`$ vertices. Repeating in the complement gives the
clique bound as well in this range. This is the common-neighbourhood
argument of Alon and Sudakov.

The size range in Theorem 2 matters. It does not show whether
$`m=T^C`$ is possible for even one fixed $C$.
