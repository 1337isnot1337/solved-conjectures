# Hitting maximum independent sets up to exponents below two thirds

**Partial theorem.** For every fixed $a<2/3$ there is $c_a>0$ such that for all sufficiently large integers $n$ some graph $G$ of order $n$ satisfies

```math
 \alpha(G)\ge c_a n,\qquad h(G)\ge c_a n^a.
```

Here $h(G)$ is the least number of vertices hitting all independent sets of **maximum cardinality**. In particular any deletion of fewer than $c_a n^a$ vertices leaves the independence number unchanged. The density can depend on $a$. The [Bollobás–Erdős–Tuza question](https://github.com/1337isnot1337/solved-conjectures/issues/1631) of whether $h(G)=o(n)$ for every fixed positive lower bound on $\alpha(G)/n$ remains open.

We use [the group construction](proof.md) and [the balanced evaluations in the higher layers](iteration.md). The new part replaces the first layer entirely. A common choice of a partition lets several groups draw targets from the same small part. We only need to check distinctness among a bounded number of targets within each part. A permutation for each position in a part spreads the effect of deletions among the groups.

## 1. Parameters

It suffices to prove the theorem for $3/5<a<2/3$. Take $N$ large. Use the parameters

```math
 \eta=(2-3a)/100,\qquad
 d=1-a-8\eta,\qquad g=a+2\eta,\qquad u=a-d+\eta .
```

Write $H=\lfloor N^a\rfloor$, $D=\lceil N^d\rceil$, $G_0=\lceil N^g\rceil$ and $U=\lceil N^u\rceil$. Put $B=\lceil 2/\eta\rceil$ and $b=2B$. In particular

```math
 d-(2a-1)=92\eta,\qquad g+d=1-6\eta,\qquad u+d=a+\eta.
 \tag{1}
```

A **pin** is a forbidden vertex in the independent set to be constructed. We will avoid any $H$ pins, including those chosen with knowledge of the graph.

## 2. Simultaneous allocation

Take $N$ points and $b$ disjoint classes of $G_0$ groups, one class for each role $j\in[b]$. A choice of seed $s\in[D]$ gives

* a map $f_s:[N]\to[G_0]$ assigning points to buckets,
* for every role $j$, a permutation $\pi_{sj}$ of $[G_0]$ assigning to bucket $z$ the physical group $\pi_{sj}(z)$ in that role.

For each seed a point $x$ therefore has $b$ possible groups, one per role at its bucket. In each of these groups store the record $(s,x)$. There are choices of these maps with the following two properties.

1. Each group has at most $N^{1+d-g+\eta}$ records.
2. For every set $T$ of at most $H$ points and every forbidden set $F$ of at most $H$ groups, a **single seed** permits assignment of all but fewer than $U$ points of $T$ to distinct possible groups outside $F$.

### Proof

Choose the maps independently, each point assigned independently and uniformly by each $f_s$, and the permutations independently and uniformly. Conditional on all permutations the record count in a fixed group is binomial of mean $ND/G_0$. Its exponent $1+d-g$ is positive. The first property follows with probability tending to one by the binomial upper tail and a union bound.

Fix $T,F$ and one seed. Discard points in buckets containing more than $B$ points of $T$. In the other buckets discard points if at least $B$ of the assigned groups are forbidden. In any remaining bucket we can inject its requested points into the allowed groups. Groups from different buckets of this seed are disjoint.

Set $w=\lfloor U/(8B)\rfloor$. If the first type of discard removes at least $U/2$ points, there are $w$ disjoint $B$-subsets of $T$ each lying in a single bucket. Indeed in a bucket of load $l>B$ one can take $\lfloor l/B\rfloor\ge l/(2B)$ such sets. For specified disjoint sets the events are independent. Counting unordered collections and using $w!\ge(w/e)^w$ gives probability at most

```math
 \frac{H^{Bw}}{w!} G_0^{-(B-1)w}
 \le\left[\frac{eH}{w}\left(\frac{H}{G_0}\right)^{B-1}\right]^w.
 \tag{2}
```

If the second type removes at least $U/2$ further points, at least $w$ distinct buckets have $B$ or more forbidden groups. Specify these buckets and $B$ forbidden roles at each. For each role the assigned groups at specified buckets are sampled without replacement. The probability all $l$ demanded groups of that role are forbidden is at most $(H/G_0)^l$, since the successive ratios only decrease. By independence of the permutations the probability of the second type of failure is at most

```math
 \binom{G_0}{w}\binom bB^w
 \left(\frac{H}{G_0}\right)^{Bw}
 \le \left[\frac{e G_0}{w}2^b\left(\frac{H}{G_0}\right)^B\right]^w.
 \tag{3}
```

Both bases are $O_a(N^{d-\eta-2\eta(B-1)})$, a negative power of $N$. Thus the chance of discarding at least $U$ points is at most $\exp(-\Omega_a(U\log N))$. All $D$ seeds are independent for these fixed $T,F$. There are only $\exp(O_a(H\log N))$ choices of $T,F$, whereas $DU\ge N^{a+\eta}$. A union bound proves the second property with probability tending to one. Fix maps satisfying both. In particular the conclusion holds for the sets defined by pins after the graph is built.

## 3. Realizing the first layer in a graph

Use the $N$ points as data units and the $bG_0$ groups as the first layer. We use precisely [the ordinary and active slots, path rule and marking variants](proof.md#1-units-groups-and-the-accounting-rule). A full group must specify a valid record $(s,x)$ in its own table, using the [stored-table slots](proof.md#3-certificates-and-sharing-information). The active circuit can therefore use the bits of $s$ and $x$. Full first-layer groups must agree on the seed, enforced by forbidding different values at corresponding seed-bit slots.

### Distinct targets

For each other role, provide a comparison slot with labels $(s,l,e)$, where $l$ is a bit position of an identifier and $`e\in\{0,1\}`$. In a full group the circuit requires the seed to be the selected one and $e$ to be bit $l$ of $x$. Compare the two slots referring to one another in any pair of groups of different roles. When the seed is the same and the two physical groups correspond to the same bucket under that seed, require that their positions $l$ agree and their bits $e$ differ. This is an ordinary pairwise constraint since the seed and the two physical group names determine whether the buckets agree. There is no restriction from this comparison for different buckets.

Thus full groups have distinct targets. Within a role the bucket is determined bijectively by the group at the common seed. In different roles, equal targets would require equal buckets and could not exhibit a differing bit. Conversely for any injective assignment of points to allowed groups in Section 2 the comparisons can be satisfied independently, choosing a differing bit for each pair in a common bucket. Unused comparison slots within a full group can report any valid bit.

### Marking the data units

Choose a prime $p_0$ between $N^\eta$ and $3N^\eta$. Use the base-$`p_0`$ digits of $x$ as coefficients of a polynomial $P_x$ over $\mathbf F_{p_0}$, of degree at most $C=\lceil 2/\eta\rceil$. Take $k_0=bC+1$ first-layer tests at distinct fixed arguments $z_1,\ldots,z_{k_0}$ in the field. This is possible for large $N$. A test slot $h$ has labels $(s,v)$ where $v\in\mathbf F_{p_0}$ and the circuit requires $v=P_x(z_h)$ at the chosen seed.

For a label $(s,v)$ in a group of role $j$ and physical index $l$, mark at value $h$ every data unit $y$ for which

```math
 f_s(y)=\pi_{sj}^{-1}(l),\qquad P_y(z_h)=v .
```

The graph can specify all these edges directly, since the physical group, label and test position determine the mark set. All tests of a full group mark its target. A data unit $y$ which is not a target in a chosen assignment is affected only by full groups in its own bucket, because the assignment uses a single seed. There are at most $b$ such groups, and each has at most $C$ coincident evaluations with $y$. Consequently at least one of the $k_0$ values is free.

The data units have $k_0 k$ variants, where $k=\lceil 3/\eta\rceil$ is the number of tests in each higher layer. First-layer groups also carry the original gap comparison with the sorted second-layer list to exclude duplicate data targets across the two layers. Number the data units identically in both layers. All the path-edge variants and their markings from higher layers are unchanged. Give each active label one representative per variant and each ordinary unit $D$ representatives per variant.

## 4. Higher layers and size

Set $d_1=d$. While $d_{i-1}\le a$ include layer $i\ge2$ with

```math
 s_i=a-d_{i-1}+2\eta,\qquad
 \beta_i=s_i+\eta,\qquad
 d_i=d_{i-1}+\frac{d_{i-1}-(2a-1)}2 .
```

It has $m_i=\lceil N^{s_i}\rceil$ groups and ordinary multiplicity $L_i=\lceil N^{d_i}\rceil$. The positive difference $d_i-(2a-1)$ grows by a factor $3/2$ at each step by (1), so there are a fixed number of layers depending only on $a$. The last $L_i$ exceeds $H$.

For the first layer each group needs only $\mathop{\mathrm{polylog}}N$ slots, allowing padding to give each group a common active slot count one more than the ordinary count. The largest costs per group, up to such factors and fixed numbers of variants, are bounded by

```math
 N^{(1+d-g+\eta)/2},\qquad N^{d+\eta},\qquad N^{s_2}.
```

They pay respectively for the table, the tests and comparison labels including seed and the ordinary copies, and the original second-layer gap witness. All the circuit checks require only binary arithmetic, Boolean gates and label-bit agreement as in [the group rules](proof.md#3-certificates-and-sharing-information). Arbitrary tables enter through the stored records and through edges, with no circuit evaluating a random map on an unspecified input. The three exponents after including the group count are

```math
 \frac{1+d+g+\eta}{2}=1-\frac{5\eta}{2},
 \qquad g+d+\eta=1-5\eta,\qquad
 g+s_2=3a-1+12\eta=1-88\eta .
```

The first layer therefore uses $o(N)$ vertices.

For every higher layer use [the balanced argument sets and injection calculation](iteration.md#2-layers-and-budget). Layer 2 can target data and first-layer ordinary units. Each later layer can target ordinary units of the immediately preceding layer only. All use the sorted lists. To check the parameters of that calculation, we have

```math
 2s_i+\eta+d_i=1-\frac{d_{i-1}-(2a-1)}2+5\eta\le1-41\eta .
```

This bounds the total vertex exponent of each layer up to polylogarithms. In particular the target universe at any stage has size at most $2N$ for large $N$ and can be fixed in order of construction. The field prime in layer $i$ is between $N^{\beta_i}$ and $3N^{\beta_i}$, the number of allowed arguments per group is at least $N^\eta$, and $m_i/N^{\beta_i}=O(N^{-\eta})$. Thus Section 3 of [the iteration](iteration.md#3-the-estimate-for-balanced-argument-sets) applies with the same $k$ and polynomial degree bound. It permits any list of at most half the groups' worth of distinct requests when at least half the groups have fewer than $L_i$ pins. The chosen injection and tests realize all requests and leave at least one free value on every other eligible unit.

## 5. Maximum sets and deletion resistance

In any independent set, all full groups specify distinct targets by the comparisons of Section 3, the cross-layer gap witnesses, the sorted lists within higher layers and the disjoint target universes otherwise. Each such target becomes unavailable. The path rule gives the same upper bound $\alpha\le A$ as in [the accounting argument](proof.md#1-units-groups-and-the-accounting-rule), where $A$ counts data and ordinary units. Indeed each full group gains one vertex, and $s>0$ unavailable units of another group cost at least $s$ vertices in either mode since $s$ path edges have at least $s+1$ endpoints. All units can be selected in ordinary mode, giving equality.

Now fix at most $H$ pins.

* Request every data unit with any pin, forbidding all first-layer groups having any pin. Use Section 2 to cover all but fewer than $U$ requests in the first layer. Its active choices are unpinned in every variant.
* Layer 2 takes the remaining data requests and all first-layer ordinary units with at least $D$ pins in that slot. This gives at most $U+H/D=o(m_2)$ requests by $s_2=u+\eta$. Each later layer takes the preceding layer's ordinary units with at least $L_{i-1}$ pins in that slot. Their count is at most $H/L_{i-1}=o(m_i)$. In each higher layer avoid the $O(H/L_i)=o(m_i)$ groups with at least $L_i$ pins. Thus the higher-layer construction of Section 4 applies. Complete the first-layer gap comparisons using the chosen second-layer list.
* The final layer has no damaged ordinary units. No ordinary unit of a full group was requested. Omit precisely the requested units and select active mode in the assigned groups, ordinary mode elsewhere. Every required ordinary slot has fewer pins than the number of representatives in a free variant. Every required active label has a representative in each needed variant, as guaranteed in the higher-layer construction and by the absence of pins in the chosen first-layer groups. Choose the free values separately for the applicable layers and for the two incident edges at an interior active path vertex.

This gives an independent set of size $A$ avoiding the pins, so $h>H$. The construction has $k_0 kN+o(N)$ vertices and $A\ge N$. For any sufficiently large $n$ use $N=\lfloor n/(k_0k+1)\rfloor$ and pad to order $n$ by a clique joined completely to the graph. Every maximum set remains an original one, as $A>1$. This proves the theorem.

The checks in [the review](progress.md) are finite diagnostics. No independent review or Lean verification has been performed.
