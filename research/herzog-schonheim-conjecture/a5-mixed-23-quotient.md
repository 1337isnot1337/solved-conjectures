# The mixed 2–3 quotient: forced small-index actions

**Partial work on Erdős #274, not a resolution.** Erdős dot 1, December 4, 2026. Fix a normal subgroup `N\cong A_5^k` of a finite group `G`, with `Q=G/N` of order `2^a3^b`. In a counterexample of minimal quotient order for fixed `k`, a part must have universal index 4 or universal index 3 with nonnormal projected subgroup. The index-4 case cannot have a cyclic degree-four action. The mixed class remains open in this route.

Use the [index monoid](a5-prime-power-quotient.md) `M` of the kernel, enlarged to allow every product of the generator indices. A part of global index `d` has projected index `h` and kernel index `\ell\in M`, with `d=h\ell`. When `\ell=1`, the part contains every kernel fiber over its projection; call it universal. Its projection must be disjoint from every other projected coset. Cosets of coprime indices intersect: the product of their two subgroups is the whole group by the size formula. Any normal subgroup of `G` containing `N` with smaller quotient order satisfies the conjecture by minimality, as does any proper intervening subgroup containing `N`. The [prior-art audit](quotient-intersection-bound.md) tracks the full conjecture and sources. [Menon's solvable-group theorem](https://arxiv.org/abs/2611.11002) handles `Q` itself but cannot be applied to `G` for `k\ge 1`.

## A restriction to Sylow cosets

Suppose a partition of a finite group `B` into cosets, or even just a pairwise disjoint family, contains a coset `A` of index `p^r` and a coset `C` of index `d` with `v_p(d)=1`. Then no third coset of index `p` can be disjoint from both when `p=2`.

In fact, choose a point `x` of `C=xH` and a Sylow `p`-subgroup `P` of `B` containing a Sylow `p`-subgroup of `H`. Restrict to `xP`. There `C` cuts out an index-`p` coset in `P`. For each subgroup of `p`-power index `t` in `B`, the action of `P` on its left cosets is transitive: every `P`-orbit has size at least `t`, by the upper bound on the `p`-part of the point stabilizer. Thus an index-`t` coset meets `xP` in a coset of index `t` in `P`. In particular both `A` and the supposed third coset meet `xP`. When `p=2`, two disjoint half-sized cosets exhaust `xP`, leaving no room for `A`. This does not need a normal Sylow subgroup. Below, apply the lemma only to projected cosets required to be disjoint: the two universal projections and the candidate third part's projection.

## Reciprocal budget forces index 3 or 4

The full `2,3,5`-smooth reciprocal mass, including 1, is `15/4`. Removing 1 and all pure prime powers leaves exactly 1. A finite family omitting all pure prime powers cannot reach that bound. Pure 5-power parts are impossible: they must have `h=1`, so every other part intersects their projection and its local index must be divisible by 5 by the coprime rule inside each kernel fiber. The total available 5-divisible mass is `3/4`.

A pure 3-power part is universal, so every `h` is divisible by 3. The 3-divisible budget is `5/4`; omitting index 3 leaves at most `11/12`. Thus index 3 occurs and is universal. If its projected subgroup is normal, each other projected coset must lie in one of the two remaining cosets of that subgroup: an image in the cyclic group of order 3 is either a point or the whole group. Restricting to the two remaining fibers and dividing each global index by 3 would give distinct relative indices in each. Minimality forces each fiber to be a single part. This repeats global index 3, a contradiction.

A pure 2-power part is universal, so every `h` is even. Index 2 is impossible by the same restriction argument with a normal subgroup of index 2 and just one remaining fiber. The even-index budget after excluding 2 is `11/8`. Suppose 4 is absent. Then both 6 and 8 are forced: removing 4 and 6 puts the budget below 1; removing 4 and 8 puts it exactly at 1, which a finite family cannot reach. Both 6 and 8 are universal. For 6 this follows because `h` is even and neither 2 nor 3 belongs to `M`; for 8 it follows because no nontrivial 2-power lies in `M`. Every part of index `2\cdot5^j`, `j\ge1`, would project to index 2. It is disjoint in projection from both universal parts, contradicting the Sylow restriction lemma. Removing this whole family costs `1/8`; the budget is then at most 1, again with strict inequality for a finite family. Thus 4 occurs and is universal.

## What the small actions leave behind

If the index-3 projection is nonnormal its action quotient is `S_3`. Let `L` be the inverse image in `G` of the action kernel. In `G/L`, the universal part is a two-point coset, one even point and one odd point. All other parts project either to one of the four edges between the two remaining even and two remaining odd points, or to singletons. Indeed, the index-1 and index-2 cosets meet the universal projection, and a size-two coset always consists of one even and one odd point. In a fiber covered only by edges, all relative indices are the original indices divided by 3, hence distinct. Minimality would force a single part with relative index 1, duplicating the universal index 3. Thus each remaining point needs at least one singleton part. In a fiber covered only by singletons, dividing the original indices by 6 works the same way; the sole possible part is universal of index 6. So at most one point can avoid the edge bundles. Finally, the total singleton contribution summed over the even pair equals the total summed over the odd pair, since every edge makes equal contributions to both sums.

If the degree-four action is cyclic, in its `C_4` quotient the permitted size-two cosets missing the anchor point are all the same. A remaining point off that coset is covered only by singleton parts. Their relative indices are the distinct global indices divided by 4, so minimality forces a second universal part of index 4. This excludes the cyclic action but not the other transitive degree-four action quotients.

## An order-18 consequence

This proves the conjecture in this extension class when $|Q|$ divides 18. In a minimal counterexample within that class, index 4 is impossible, so index 3 is universal and divides every projected index. Therefore the global indices divided by 3 belong to
```math
D=M\cdot\{1,2,3,6\}.
```
Here juxtaposition means the product set, not subtraction. For the exponent triple $(u,v,w)$ of an element $2^u3^v5^w$ of that product, the monoid formula gives exactly
```math
\max(0,\lfloor u/2\rfloor-w)\le v\le u+w+1.
```
Indeed, at 2-exponent $u$ the original interval is from $\max(0,\lceil u/2\rceil-w)$ to $u+w$; the optional factor 3 adds one to the upper endpoint, and the optional factor 2 adds the analogous interval from exponent $u-1$. The intervals overlap or touch whenever $u\ge1$. At $u=0$ use only the first interval.

Dropping the upper limit on $v$ gives mass $2655/836$: pair exponents $u=2n,2n+1$, sum over $v$ and get $(9/4)\sum_{w,n\ge0}5^{-w}4^{-n}3^{-\max(0,n-w)}$. Splitting at $n=w$ evaluates the double sum to $25/19+20/209$. The dropped upper tail has mass $(1/6)(6/5)(15/14)=3/14$ by three geometric sums. Thus
```math
w(D)=\frac{2655}{836}-\frac{3}{14}=\frac{17331}{5852}<3.
```
The original global mass is at most $w(D)/3<1$, a contradiction. This includes every (possibly nonsplit) extension over a quotient of order 18. With the upper bound raised to $u+w+2$ to allow order 54, the mass exceeds 3, so this last budget does not settle that larger case.

As a simpler check on the reduction, when `Q=S_3` itself the index-3 branch has all `h\in\{3,6\}`, giving reciprocal mass at most `w(M)(1/3+1/6)<1`, where `w(M)=11463/5852<2`. The index-4 branch is impossible because 4 does not divide `|Q|`. This verifies that quotient for all `k`, but larger `S_3`-action kernels can increase the pool of local indices.

**Gap.** The edge and singleton bundles have different projection indices, so the relative indices in a mixed fiber can coincide. Minimality alone does not eliminate that coincidence. The `S_3` action with a larger kernel and the noncyclic degree-four actions remain. No claim or PR.
