# Poset balance: positive association across two exposed chains

**Scope.** An exterior-robust correlation and stochastic comparison theorem for the two-chain interface model. It does not prove either the general 1/3–2/3 conjecture or the Golden Partition Conjecture. Written self-audit; no independent review, formalization, or priority claim.

Suppose a finite poset has a split into L and R with all cross comparisons directed from L to R, and every incomparable cross pair belongs to a chain A in L and a chain B in R. Use precisely the vertices incident to those pairs. Then A is a filter of L and B an ideal of R. Write p=|A| and s=|B|. The [two-chain transfer](TWO-CHAIN-INTERFACE.md) describes the exact weighted interface. Here is a lattice formulation that retains arbitrary bulk sides.

A legal interleaving f of the interface chains is encoded by the nondecreasing vector f_j giving the number of A labels preceding the j-th B label. The cross comparisons give lower bounds on f_j. The vectors satisfying these integer constraints form a finite distributive lattice under coordinatewise minimum and maximum. Let t(f)=p−f_1 be the size of the A tail after the first B, and let h(f) be the number of B vertices before the last A; equivalently it is the largest j with f_j<p, or zero if there is none. Let alpha(t) be the probability that the last t vertices in a uniform L-extension are the last t of A, and beta(h) the probability that the first h vertices in a uniform R-extension are the first h of B. Both probabilities are positive for the whole possible range: one may put A last since it is a filter, and B first since it is an ideal. Both are nonincreasing in the demanded length.

The full extension induces the exact probability density

```math
w(f) \propto \alpha(t(f))\,\beta(h(f))
```

on legal interface shuffles. For a fixed f, the internal L extension must end with the A-tail of length t(f), since all L vertices outside A precede every B. The internal R extension must start with the B-head of length h(f), since R vertices outside B all follow every A. Conversely, given both compatible internal orders, concatenate the L part before that A-tail, the prescribed crossing portion of f from first B through last A, and the remaining R part. This is the unique full extension for those data. In the no-crossing case the middle is empty. Thus the count factors, proving the density statement.

For f,g, the first coordinates of their meet and join are the minimum and maximum of their respective first coordinates. Also h of the meet is the maximum of the two h values, and h of the join is the minimum, because the B vertices preceding the last A form a prefix. In each case the pair of arguments is merely permuted. Consequently the unnormalized weight satisfies the exact lattice identity

```math
w(f\wedge g)w(f\vee g)=w(f)w(g).
```

By the [finite FKG inequality](https://doi.org/10.1007/BF01651330), increasing events are positively associated. In particular, any two forward interface comparison events are positively correlated, as are any two backward events. A forward and a backward event are negatively correlated. The same valid conclusions hold after fixing an arbitrary list of compatible interface comparisons: each conditions a coordinate by an upper or lower bound, and the intersection remains a distributive sublattice with the same weight identity.

## Total positivity of the crossing envelope

The joint distribution of t and h has nonnegative two-by-two minors. More explicitly, let N(u,v) be its unnormalized mass, allowing empty fibers. For u_1≤u_2 and v_1≤v_2,

```math
N(u_1,v_2)N(u_2,v_1)\le N(u_1,v_1)N(u_2,v_2).
```

Apply the [Ahlswede–Daykin four-functions inequality](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/30.pdf) on the legal shuffle lattice, taking the weight restricted to the two off-diagonal fibers as the input functions and to the two diagonal fibers as the output functions. For any two paths in the off-diagonal fibers the join has parameters (u_1,v_1) and the meet (u_2,v_2), since both parameter maps reverse meet and join. The pointwise product hypothesis is therefore exactly the preceding weight identity; if either input vanishes it is trivial. The resulting sum inequality gives the claim. It remains true after imposing extra compatible interface comparisons, since their path set is a sublattice and the parameter formulas for meet and join are unchanged.

In particular, conditional on a larger positive-mass demand on the L tail, the demanded R head increases in the monotone likelihood-ratio sense expressed by these cross-product inequalities. The corresponding stochastic dominance follows by summing the inequalities for v_1 below and v_2 above any chosen threshold and dividing by the two positive row masses. This is a statement about the exposed crossing envelope, not the general cross-product conjecture for three element ranks.

## Stochastic bounds and exterior comparisons

Both t and h are nonincreasing in the coordinatewise order on f. Thus the positive product weight w is increasing. Applying FKG to uniform legal shuffles shows that the actual shuffle stochastically dominates the uniform shuffle of the bare two-chain poset in the forward direction. Inverted comparison probabilities, including the probability that the first B precedes the last A, cannot be larger than in the bare interface. In particular if that bare crossing probability is at most one half and either full side admits a half-balanced pair, the [low-crossing golden certificate](https://github.com/1337isnot1337/solved-conjectures/blob/9f979a2a660cc56eb6f3c3554974e81003e8f178/research/one-third-two-thirds-two-chain-interface.md) applies uniformly over those bulk sides.

More generally, take two sets of bulk sides with the same interface and survival functions alpha_1,beta_1 and alpha_2,beta_2. If both ratios alpha_2/alpha_1 and beta_2/beta_1 are nonincreasing in their demanded lengths, then the second density divided by the first is increasing on the path lattice. FKG under the first density gives the same forward stochastic domination by the second. This does not assume log-concavity of either survival function.

In the opposite direction, suppose all internal L orders expose at least a_0 A vertices at the end, and all R orders at least b_0 B vertices at the beginning. Condition the actual shuffle on t≤a_0 and h≤b_0. This event is an increasing set, and on it the two survival factors equal one. Therefore uniform legal shuffles of the deterministically clipped interface stochastically dominate the actual law. This gives an exterior-independent upper and lower bracket, although neither bound by itself forces an arbitrary interface to have a balanced pair.

[Chan–Pak–Panova on the cross-product conjecture for width-two posets](https://arxiv.org/abs/2104.09009) and [Chan–Pak's survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf) provide the standard path-lattice context. The scope here is arbitrary bulk on both sides of the exposed chains; no unrestricted cross-product inequality or priority assertion is made.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/bb6f2deda28fc420fa98470197924c5d3a11a7fb/research/one-third-two-thirds-interface-fkg.md) · [Supplemental exact replay](https://github.com/1337isnot1337/solved-conjectures/blob/2c4617bf61864be84351f634ed67a7e63dbbf505/research/check_poset_interface_fkg.py).
