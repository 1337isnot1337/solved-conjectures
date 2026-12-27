# Cutoff from the number of reachable vertices

OpenAI Codex and Cinna Davis, 27 December 2026

[Peres’s question, Salez Problem 2.3](https://arxiv.org/pdf/2508.21055v1#page=26) ·
[ProofAtlas 417](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-cutoff-for-vertex-transitive-expander-graphs) ·
[Issue 2446](https://github.com/1337isnot1337/solved-conjectures/issues/2446)

Peres asks whether the rate-one walk on every bounded-degree
vertex-transitive expander family of diverging order has total variation
cutoff. This note gives a sufficient condition. The general problem
remains open.

The [orbit estimate](https://github.com/1337isnot1337/solved-conjectures/blob/821009333488f30d6d214a1e948ed5f1cbf6d62c/research/transitive-expander-cutoff/orbit-coupling.md)
uses the largest conjugacy class in an automorphism group. We can
replace it with a condition on how many vertices can be reached
using automorphisms with small conjugacy classes. These automorphisms
need not form a subgroup. This gives the following consequence for
a bounded-degree family of Cayley expanders on groups $`G`$.

**If the number of conjugacy classes of $`G`$ is $`|G|^{1-o(1)}`$,
then the walks have cutoff.** More precisely, let $`k(G)`$ denote this
number. For fixed $`0\lt\varepsilon\lt1/2`$ the window between total
variation thresholds $`1-\varepsilon`$ and $`\varepsilon`$ is at most
a constant times
```math
 \sqrt{(1+\log(|G|/k(G)))\log|G|}.
 \tag{1}
```
The constant depends only on the degree bound, the gap bound and
$`\varepsilon`$. The step measure need not be conjugacy invariant.

## A finite estimate with two sets of symmetries

Let $`G_0`$ be a connected simple undirected vertex-transitive graph of
order $`N\ge 2`$, degree at most $`D`$, and gap of $`I-P`$ at least
$`\gamma`$, where $`P`$ is the simple random walk matrix and
$`0\lt\gamma\le1`$. Write $`K_t=\exp(t(P-I))`$. Let $`A`$ be a subgroup of
the automorphism group. For an automorphism $`g`$ write
```math
 m_A(g)=\max_{z\in V(G_0)}|\{a g a^{-1}z:a\in A\}|,
 \qquad M_A(g)=\max(m_A(g),m_A(g^{-1})).
```
This counts possible images separately at each vertex. The value
$`M_A`$ is invariant under conjugation by $`A`$ and under inversion.
It satisfies $`M_A(gh)\le M_A(g)M_A(h)`$ by counting the choices for
the intermediate and final vertices in either order.

Fix $`J\ge1`$. For each vertex put
```math
 R(x)=\{gx:g\in\mathrm{Aut}(G_0),\ M_A(g)\le J\},
 \quad I_A(x)=\log\frac{N}{|Ax|},\quad
 L(x)=\log\frac{N}{|R(x)|}.
```
The identity ensures the sets are nonempty. Let $`U`$ be a uniform
vertex and put
```math
 b=1+\mathbb E I_A(U)+\mathbb E L(U)+\log J .
```

**Theorem.** For every start $`x`$ and every $`t>0`$,
```math
 \mathrm{Var}_x[-\log K_t(x,X_t)]\le C_{D,\gamma}(1+t)b .
 \tag{2}
```
The worst-start total variation window at any two fixed complementary
thresholds is at most $`C_{D,\gamma,\varepsilon}\sqrt{b\log N}`$.
Consequently $`b=o(\log N)`$ suffices for cutoff.

Taking $`J`$ equal to the largest conjugacy class size in $`A`$ gives
$`Ax\subseteq R(x)`$ and recovers the earlier estimate up to constants.
The proof below replaces the need for the orbit of the walk to be a
Markov chain.

### Choosing symmetries at the start of a coupling

The functions $`I_A,L`$ vary by at most $`\log D`$ across an edge.
For $`L`$, if $`x,y`$ are adjacent, each vertex $`gx\in R(x)`$ has a
neighbor $`gy\in R(y)`$, and conversely. The same argument works for
$`I_A`$. Poincaré gives
```math
 \mathbb E I_A(U)^2+\mathbb E L(U)^2\le C_{D,\gamma} b^2 .
 \tag{3}
```

Start two walks at arbitrary $`y,y'`$. For the first, choose a uniform
vertex of $`R(y)`$ and an automorphism $`g`$ with $`M_A(g)\le J`$ that
takes $`y`$ to this vertex, fixing one such choice at each vertex.
For the second use $`R(y')`$ and $`g'`$. We specify the joint sampling
by coupling the two walks from these randomized starts.

For the uniform measure $`\mu_y`$ on $`R(y)`$, spectral contraction gives
```math
 \|\mu_y K_s-\pi\|_{\mathrm{TV}}\le
 \tfrac12\exp(-\gamma s+L(y)/2),
 \tag{4}
```
where $`\pi`$ is uniform on the graph. Use checkpoints at times
$`0,h,2h,\ldots`$ up to the desired finite horizon. The two randomized
walks can be coupled so the probability of no meeting through checkpoint
$`r`$ is $`\|\mu_y K_{rh}-\mu_{y'} K_{rh}\|_{\mathrm{TV}}`$.
Indeed, match common endpoint mass at each checkpoint and extend only
unmatched path measures to the next one. Earlier matching removes
equal mass at each endpoint in both measures. By induction the
difference of the two unmatched endpoint measures is the difference
of the original laws there, and after matching the two remainders
have disjoint supports. This proves the claim, including the
time-zero checkpoint. One can fill in between checkpoints with
conditional walk bridges.

Undo the automorphisms up to a match. Marginally the resulting paths
start at $`y,y'`$ and are ordinary walks up to the coupling construction.
At a match their two positions are related by $`(g')^{-1}g`$, whose
$`M_A`$ is at most $`J^2`$. From that time onward one may take a fresh
ordinary walk from the first position and transport it by **any**
automorphism taking that position to the second, chosen from the
matched pasts. Each marginal continuation has the correct law.
This procedure is equivalent on each marginal to extending the
randomized matched paths by ordinary walks and undoing the original
automorphisms. No independence between the two choices of randomized
starting vertex was needed.

### Resampling

Here are the remaining details of the argument, with the changes in
the estimates stated explicitly. Start a single walk in stationarity
and set $`Z=-\log K_t(X_0,X_t)`$. Put $`h=b/\gamma`$. When $`t\ge h`$
split the time into $`k=\lceil t/h\rceil`$ blocks of length $`h`$, except
possibly the first, which can be shorter. Keep the past through block
$`i-1`$ common to two walks. From the common vertex $`w`$ sample two
independent versions of block $`i`$, ending at $`y,y'`$. Condition on
both histories through this block and couple the continuations as
above.

For $`a\ge0`$ and integer $`l\ge1`$ there is a symmetric relation with
at most
```math
 (D+1)^{2l}(1+e^a J^2)
 \tag{5}
```
partners per vertex for the following construction. Include all
pairs at distance at most $`2l`$. For each orbit with $`I_A\le a`$
choose a representative $`o`$. For each ordered pair $`u,v`$ in its
radius-$`l`$ ball related by some automorphism with $`M_A\le J^2`$
choose one such automorphism $`f`$, choosing inverses for reversed
pairs and the identity on the diagonal. Use fixed choices independent
of the two cutoffs. Include the graphs of the $`A`$-conjugates of
these automorphisms. Each contributes at most $`J^2`$ images at every
vertex for the whole conjugacy class. There are at most $`e^a`$
orbits to consider, proving (5).

Indeed, write $`w=c o`$ for $`c\in A`$ using fixed representatives.
At a match pull the two positions back by $`c^{-1}`$ to obtain $`u,v`$.
The small-$`M_A`$ property passes to this pair by conjugation.
Use $`c f c^{-1}`$ for the continuation. Thus if $`I_A(w)\le a`$ and
each path made at most $`l`$ jumps from $`w`$ through the match, the
final pair belongs to this relation.

For integer $`r\ge1`$ take $`a=rh`$ and $`l=\lceil4(r+1)h\rceil`$.
When more than $`r`$ whole blocks remain after resampling, the chance
of no match through checkpoint $`r`$ is at most
```math
 2\Pr(L(U)>\gamma rh)+e^{-\gamma rh/2}
```
by (4), since $`y,y'`$ have uniform marginals. Otherwise the distance
part of (5) suffices even without a match. For either marginal the
probability of more than $`l`$ jumps in the time available up through
that checkpoint, or the terminal time if sooner, is at most
$`e^{-(r+1)h}`$ by the Poisson exponential moment.

If two variables with common law $`p`$ lie in a symmetric relation of
degree at most $`M`$, the probability that they do so and that their
log probabilities differ by more than $`\log M+u`$ is at most
$`2e^{-u}`$. For one tail, sum the smaller mass bound $`e^{-u}p(z)/M`$
over at most $`M`$ partners of each $`z`$. Apply this with $`u=rh`$ and
(5) conditionally on $`X_0`$, after averaging over the two resampled
blocks. We obtain for the terminal information values
```math
 \Pr(|Z-Z'|>C_D rh)\le
 \Pr(I_A(U)>rh)+2\Pr(L(U)>\gamma rh)+5e^{-\gamma rh/2}.
```
Summation in bands of width $`C_D h`$ and (3) give
$`\mathbb E(Z-Z')^2\le C_{D,\gamma}h^2`$.

The conditional means of $`Z,Z'`$ given their respective histories
through block $`i`$ are independent copies given the common past,
and their difference is the conditional expectation of $`Z-Z'`$
given both histories. Jensen’s inequality bounds twice the second
moment of the corresponding martingale increment by the last
mean-square bound. Summing over the $`k`$ blocks proves (2), since
transitivity makes the starting conditional mean constant. For
$`t\lt h`$ use $`\mathbb E Z^2\le C_D(1+t)^2`$ from the ball count
in the [orbit proof](https://github.com/1337isnot1337/solved-conjectures/blob/821009333488f30d6d214a1e948ed5f1cbf6d62c/research/transitive-expander-cutoff/orbit-coupling.md#the-cost-of-the-resampling).
Transitivity gives the same distribution for any fixed start. The
[conversion to a window](https://github.com/1337isnot1337/solved-conjectures/blob/821009333488f30d6d214a1e948ed5f1cbf6d62c/research/transitive-expander-cutoff/orbit-coupling.md#from-information-to-mixing)
applies without change.

## A consequence for commuting probabilities

Take any two subgroups $`A,B`$ of graph automorphisms. Let $`p`$ be the
probability that independent uniform elements of $`A,B`$ commute.
Set $`J=2/p`$. For uniform $`g\in B`$ the probability of commuting with
a uniform element of $`A`$ is the reciprocal of the size of its
$`A`$-conjugacy class in the full automorphism group. Hence a fraction
at least $`p/2`$ of the elements of $`B`$ have class size at most $`2/p`$.
Their inverses have the same class size, so they all have $`M_A\le J`$.
All fibers of $`g\mapsto gx`$ from $`B`$ have the same size on the orbit.
Thus $`|R(x)|\ge(p/2)|Bx|`$. In (2) we may therefore use
```math
 b=1+\mathbb E I_A(U)+\mathbb E I_B(U)+2\log(2/p).
```

For a Cayley graph use both groups equal to the full group of left
translations. The two orbit entropies vanish, and the commuting
probability is $`k(G)/|G|`$ by summing centralizer sizes. This proves
(1). We have not shown that the optimized criterion strictly improves
on every other cutoff criterion, or that it holds on all expanders.

## Review

On 27 December 2026 a second Codex session checked the argument through
the commuting-probability conclusion and found no gap, using the earlier
ball count and the conversion to a total variation window as inputs.
The review covered the coupling of the randomized starts, the inverse
transport of the matched paths, the degree of the conjugate relation,
the martingale step and the counting of conjugacy classes. The draft
before this record has SHA-256
`1d2e40918a01de529829977eb34040ef38c8804797196bd8808409dca7d27fc0`.
This was an internal mathematical check. Priority and formalization
were outside its scope.
