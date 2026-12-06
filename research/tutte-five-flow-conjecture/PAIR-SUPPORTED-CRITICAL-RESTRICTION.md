# Physical pair responses and induced full criticality

**Reviewed partial research, December 1, 2026.** Start with the original
smallest simple cubic bridgeless graph $`G`$ having no nowhere-zero
$`\mathbb F_5`$ flow. Use its saved three-edge connectivity, cyclic
six-edge connectivity and girth at least eleven. The minimality used
below is only for a smaller simple bridgeless cubic graph, as in the
[actual deletion source](FULL-FOUR-PORT-RESPONSE.md#1-actual-source-and-deletion-guards).
No minimality for an arbitrary multigraph or affine boundary is assumed.

This proves every nonzero pair-error response in the original graph and
upgrades the [anchored private-support restriction](ANCHORED-PRIVATE-SUPPORT-RESTRICTION.md)
to preserve full vertex-identification criticality of its actual pushed
boundary. It does not bound the retained graph or preserve the original
weak-set objective.

The [two-cut and original-source continuation](TWO-CUT-ORIGINAL-SOURCE-COMPRESSION.md)
retains the full affine critical source through induced two-cut restrictions.
Magnitude-two responses give an exact original corrected-allocation lift
and its exterior costs. A pole-free two-state branch can instead become
a three-edge charged path with the original objective evaluated after
physical return. Pair responses at its two new vertices, favorable costs
and graph-order control remain explicitly limited.

## 1. A simple reconnection of the six physical ports

Let $`u,v`$ be distinct nonadjacent original vertices. Write their three
distinct neighbours as $`A=N(u)`$ and $`B=N(v)`$. Delete $`u,v`$ and their
six physical edges, and choose a bijection $`\pi:A\to B`$. For each
$`a\in A`$ add the edge joining $`a`$ to $`\pi(a)`$. Port incidences remain
independently labelled even when one vertex belongs to both $`A`$ and
$`B`$. This is the construction in PCF1.

A pair $`(a,b)`$ is forbidden if $`a=b`$, or if $`ab`$ is an old surviving
edge. There is at most one forbidden pair among the nine possibilities:

* Two common neighbours of $`u,v`$ give an original four-cycle, so there
  is at most one loop-forbidden pair $`(w,w)`$.
* With $`A`$ and $`B`$ disjoint, two old edges between them give a
  four-cycle if they share an endpoint, or a six-cycle through $`u,v`$
  otherwise. Thus there is at most one old-edge-forbidden pair.
* If $`w`$ is a common neighbour, an old cross edge incident to $`w`$
  gives a triangle through $`u`$ or $`v`$. An old cross edge $`ab`$ with
  $`a,b\ne w`$ gives the five-cycle $`u,a,b,v,w,u`$. Hence no old cross
  edge occurs together with the common-neighbour obstruction.

All are forbidden by the actual girth. A bijection avoiding the possible
single forbidden pair exists: only two of the six bijections use a
prescribed entry. Two different added edges cannot coincide unordered:
that would require two distinct vertices common to $`A`$ and $`B`$.
Therefore the reconstructed graph $`H`$ is simple. Each port is used once;
a common neighbour loses two old incidences and receives two distinct
new ones. Every retained vertex has degree three, and $`H`$ has
$`|V(G)|-2`$ vertices. This proves PCF2.

## 2. The reconstructed graph is connected and bridgeless

Suppose $`H`$ has a nonempty proper vertex shore $`S`$ with
$`k=|\delta_H(S)|\le1`$. This covers both disconnection, $`k=0`$, and a
bridge, $`k=1`$; no connectivity of either shore is assumed. Put
$`s=|S|`$ and $`e=e_G(S)`$, and define the following physical counts:

* $`a`$ counts old incidences from $`S`$ to $`\{u,v\}`$;
* $`b`$ counts old surviving edges from $`S`$ to $`V(H)\setminus S`$;
* $`t`$ counts added edges internal to $`S`$;
* $`x`$ counts added edges crossing $`S`$.

All counts retain their actual port multiplicities. They satisfy

```math
k=b+x,\qquad a=2t+x,\qquad 3s=2e+a+b.\tag{PCF3}
```

The two original $`G`$ cuts at $`S`$ and $`S\cup\{u,v\}`$ have sizes
$`a+b`$ and $`6-a+b`$, respectively. Both are proper nonempty cuts,
since both retained shores are nonempty. Original three-edge
connectivity gives

```math
a+b\ge3,\qquad 6-a+b\ge3.
```

As $`b\le k\le1`$, it follows that $`2\le a\le4`$, and both of these
original cut sizes are at most five. In particular cyclic six-edge
connectivity applied to the cut at $`S`$ implies that $`G[S]`$ or
$`G[V(H)\setminus S]`$ is a forest: if its other $`G`$ shore is the
forest, its induced retained subset is too. Exchange the names of the
retained shores if necessary so $`G[S]`$ is a forest. The same bounds on
$`a,b`$ remain true after this exchange. This proves PCF4.

If that forest has $`c\ge1`$ components, then $`e=s-c`$, and PCF3 yields

```math
s=a+b-2c\le3.
```

Consequently the original induced graph $`G[S\cup\{u,v\}]`$ has at
most five vertices and is also a forest by girth eleven. Nonadjacency
of $`u,v`$ makes its edge count exactly $`e+a`$, so

```math
e+a\le s+1,\qquad s+a\le b+2\le k+2.\tag{PCF5}
```

On the other hand $`e\le s-1`$, $`t\le a/2`$ and cubic degree summation
in $`H`$ give

```math
k=3s-2(e+t)\ge s+2-a.
```

Combining this with PCF5 gives $`s\le k\le1`$. Since $`S`$ is nonempty,
$`s=1`$. But $`H`$ is simple and cubic, so a singleton shore has cut
size three, contradicting $`k\le1`$. Thus no such shore exists:
$`H`$ is connected and bridgeless. This proves PCF6 without applying
cyclic connectivity at an original seven-edge cut or assuming a
connected shore.

## 3. Every original pair has every nonzero error magnitude

The actual minimum now gives $`H`$ a nowhere-zero $`\mathbb F_5`$ flow.
Lift each added edge $`ab`$, with $`a`$ adjacent to $`u`$ and $`b`$
adjacent to $`v`$, to the two physical edges $`au`$ and $`vb`$: if the
added edge has current $`z`$ from $`a`$ to $`b`$, put the same current
on $`a\to u`$ and $`v\to b`$. Every retained vertex has exactly its
old divergence. All six restored edge currents are nonzero. The only
possible divergences are opposite values at $`u,v`$. If they were both
zero, this would give the forbidden nowhere-zero flow on $`G`$. Hence
the lifted assignment $`\eta`$ satisfies

```math
B\eta=t(e_u-e_v),\qquad t\in\mathbb F_5^*.\tag{PCF7}
```

Here and below $`B`$ denotes the tail-minus-head incidence matrix, and
$`e_u`$ denotes the unit vector at vertex $`u`$. Multiplying all physical
currents by any nonzero scalar preserves their nonvanishing and realizes
every prescribed nonzero $`t`$. This scalar argument is licensed here
because the original background boundary is zero. It will not be
imported into the later affine restrictions.

For an adjacent pair with physical edge $`f=uv`$, the actual private
witness has boundary zero and only $`f`$ zero. The
[pole-edge deletion source](FULL-FOUR-PORT-RESPONSE.md#1-actual-source-and-deletion-guards)
and the [remaining-edge private witnesses](FULL-FOUR-PORT-RESPONSE.md#5-every-physical-edge-is-essential-in-some-mixed-ratio-cover)
together supply this statement for every physical edge. Filling $`f`$
with any nonzero current yields the same pair-error conclusion, again
for every nonzero magnitude. Thus every original unordered vertex pair
has an actual nowhere-zero response of boundary $`t(e_u-e_v)`$ for
every $`t\in\mathbb F_5^*`$. This proves PCF8.

Identifying $`u,v`$ annihilates their error and leaves all nonloop
physical edges nonzero. In the adjacent case the sole internal edge
$`f`$ is deleted. Every pair-identification quotient therefore has a
nowhere-zero flow for its pushed zero boundary. Any proper vertex
partition is obtained by first merging one pair and then merging
further vertices. Pushing the flow through these identifications keeps
every nonloop physical current, even when parallel edges occur; an
internal edge contributes zero to the bag's total divergence.
Consequently $`G`$ is fully vertex-identification-critical for the zero
boundary. This is PCF9.

## 4. Enlarge the common support while retaining every physical edge

Use the [anchored reference and private columns](ANCHORED-PRIVATE-SUPPORT-RESTRICTION.md#1-the-literal-source-and-its-reusable-affine-form)
$`j,X_f`$ and distinct poles $`p,q`$. Initially
$`Bj=c(e_p-e_q)`$ with $`c=2`$. Besides one private witness $`\phi_f`$
for every physical edge, choose one of PCF8's nowhere-zero pair
responses $`\eta_{uv}`$ for every unordered pair. Their nonzero error
magnitudes and orientations are fixed after this choice; they need
not all be equal.

The reusable affine input is a connected simple subcubic graph
$`\Gamma`$ with at least three vertices and girth at least eleven,
distinct retained poles $`p,q`$, an absent boundary $`b`$, a nowhere-zero
reference $`j`$ with $`Bj=b+c(e_p-e_q)`$, $`c\ne0`$, all $`b`$-private
witnesses, and all pair responses with boundary $`b+\kappa_{uv}`$,
where $`\kappa_{uv}`$ is some nonzero multiple of $`e_u-e_v`$.
Define $`X_f(f)=0`$, $`X_f(a)=\phi_f(a)-j_a`$ for $`a\ne f`$, and
$`Y_{uv}=\eta_{uv}-j`$. Thus

```math
BX_f=j_fa_f-c(e_p-e_q),\qquad
BY_{uv}=\kappa_{uv}-c(e_p-e_q),\tag{PCF10}
```

where $`a_f`$ is the physical incidence column of $`f`$.

Let $`U`$ be the union of supports of all $`X_f`$ and $`Y_{uv}`$.
Every edge outside $`U`$ has its literal $`j`$ current in every pair
response and every private witness except its own zero. The
[connectivity and bridge proofs](ANCHORED-PRIVATE-SUPPORT-RESTRICTION.md#2-the-common-used-support-is-connected-and-bridgeless)
use only the private column equations projected to $`U`$ components or
a $`U`$ cut; they therefore apply to this enlarged $`U`$ unchanged.
In particular $`U`$ is connected and bridgeless, and unused physical
edges form a matching. This is a new support, not an assertion about
the older edge-only support.

On a nonpole degree-two $`U`$ chain, a chain-edge private index has
every unused third incidence fixed at $`j`$. The
[chain propagation argument](ANCHORED-PRIVATE-SUPPORT-RESTRICTION.md#3-every-nonpole-degree-two-chain-has-at-most-four-edges)
therefore proves that its signed reference currents $`\alpha_i`$ are
pairwise distinct and its length is at most four. The same explicit
guard for other private indices remains: an unused private-zero edge
incident to a chain interior is an exception to its constant-difference
argument.

For a pair response with both error endpoints outside a four-chain
interior, $`\eta_{uv}-j`$ has zero divergence at every internal chain
vertex; the poles also lie outside, and all unused third incidences
are fixed. Its signed difference is constant on the chain. All four
response currents are nonzero, and the $`\alpha_i`$ exhaust
$`\mathbb F_5^*`$. The only possible constant is zero. Thus every such
pair response equals $`j`$ on the entire four-chain. There is no private
zero exception for this pair statement; the explicit requirement is
on its two error endpoints. This proves PCF11.

## 5. Full criticality survives the induced restriction

Remove simultaneously the interiors $`D`$ of all maximal four-chains
and put $`H=V(\Gamma)\setminus D`$, retaining $`p,q`$. The
[simultaneous deletion proof](ANCHORED-PRIVATE-SUPPORT-RESTRICTION.md#4-simultaneous-deletion-of-all-four-chain-interiors)
still applies to this $`U`$: two chain-edge private witnesses give a
literal circulation through one four-chain, zero on all other
four-chains and unused edges, hence a return path in the same $`U[H]`$.
This proves $`U[H]`$ connected without suppressing or forgetting any
original edge.

Every retained private index and every pair response with both
endpoints in $`H`$ equals $`j`$ on every edge outside $`\Gamma[H]`$.
This includes all unused matching edges between deleted interiors or
from an interior to $`H`$. Define exactly the old pushed boundary

```math
b_H(v)=b(v)-\sum_{a\in\delta_\Gamma(H,D)}B_{v,a}j_a.
```

The retained reference and private witnesses satisfy the anchored
restriction identities. A nowhere-zero $`b_H`$ assignment would extend
by $`j`$ on the whole omitted exterior to the absent $`b`$ assignment.
Each retained pair response has boundary $`b_H+\kappa_{uv}`$ and
remains nonzero on every retained edge. Identifying its two endpoints
annihilates the error; further identifications push its flow as in
PCF9. Hence $`\Gamma[H]`$ is fully vertex-identification-critical for
its actual pushed boundary. This proves PCF12.

The retained private and pair family, $`j,p,q,c`$, satisfy precisely
the same reusable affine input. Recompute $`U`$ using only retained
indices and pairs, then repeat any nonempty four-chain deletion. The
process terminates because it removes vertices. All outside current
assignments compose literally. If at most two vertices remain, retain
that separate terminal case rather than invoking the
at-least-three-vertex bridge argument. Otherwise all nonpole degree-two
$`U`$ chains have length at most three, and full identification
criticality of the pushed boundary has been retained at every step.

The original cubic degree pattern, zero boundary and weak-set objective
are not inherited. The pushed boundary may spread, and the
higher-degree core is not bounded. No independent binary-port
substitution, zero-middle collapse or original-order contradiction
follows from this reduction.

## Written-proof review and remaining scope

The author derived and read the complete PCF1–12 proof. The coordinating
reviewer and the three-flow reviewer independently read the entire
held draft and passed its argument, including the actual deletion and
private-witness source and the full anchored restriction. The reviewed
draft hash is
`4d1843e0fedf39ec644939daab045bd7cdfd2eccab77e5cc45efcc3518570d01`.
The saved version makes explicit that the private-witness source uses
both Sections 1 and 5 of FULL-FOUR-PORT-RESPONSE. The author,
coordinating reviewer and three-flow reviewer have each read and passed
the entire saved proof and both navigation diffs. No numerical test, formal
verification, external publication or finite-core theorem is claimed.
