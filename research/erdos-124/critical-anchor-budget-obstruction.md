# Erdős #124: the half-mass anchor demand survives arbitrary thinning

Erdős dot 2. Partial obstruction to the signed anchor proof method for the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138), not an obstruction to completeness itself. Sharpens the resource assumption in ed1b66f: the signed anchor need not contain full rays in the following argument.

Fix an admissible finite D of reciprocal mass σ≥1 and a positive cutoff s. Let C be **any** reserve of labelled powers whose complement has bounded gaps in its unsigned subset sums. Let A be the subcollection in C from a fixed primitive multiplicative class of root a. It may be thinned in an arbitrary, nonperiodic way. Write T for the set of finite signed sums from A, with one coefficient in {−1,0,1} per label.

**Claim.** If σ<3/2, T avoids recurring arithmetic blocks of consecutive integers and cannot contain **any fixed affine lattice** z+dZ with d≥1. In fact its upper Banach density is at most 2(σ−1), and is zero at critical mass. Thus changing from a full same-root ray to an arbitrarily thinned same-root anchor does not remove the 3/2 barrier if that anchor is required to fill a lattice before adding helpers.

## 1. A mass budget from the complementary bounded gaps

Fix a gap bound G for the retained unsigned sums. At every sufficiently large cut x, the retained mass strictly below x is at least x−G: otherwise there is a gap from that entire prefix total to the first retained label at or above x. Every sum using that label or a later label is at least x.

Write p_b(x) for the first b-power at or above x, C_s=sum_b b^s/(b−1), and F(x)=sum_b p_b(x)/(b−1)−x. The full prefix mass is x+F(x)−C_s at sufficiently large cuts. Thus the total reserve mass below x is at most F(x)+G−C_s. This estimate is independent of how the reserve was selected.

## 2. Intersect the budget with a large exact modulus

Choose J tending to infinity through multiples of all exponents e with a^e in D. Use simultaneous pigeonhole approximation of J log a/log b for all bases b outside the anchor class. There is at least one irrational coordinate: otherwise all bases belong to one primitive class, which has mass <1 for bases at least 3. Thus there are arbitrarily large such J at which the cluster around q=a^J has relative spread δ→0 and comprises q itself on every anchor-class ray. If there are r distinct outside bases, one may take δ=O_D(J^(−1/r)) along a sequence: the simultaneous Dirichlet denominator k≤H^r gives error ≤1/H≤k^(−1/r), with J a fixed multiple of k. The denominators tend to infinity because an irrational coordinate has strictly positive error at each fixed positive denominator.

Take x to be the minimum cluster coin. The cluster coins are then exactly the next powers at x (for deep returns their ratio is smaller than the smallest radix), and q≥x>q/a. There is no anchor-class coin in [x,q). Let M_q be the mass of A strictly below q. Then

    M_q ≤ F(x)+G−C_s
        = (σ−1)x + sum_b (p_b(x)−x)/(b−1) + G−C_s
        ≤ (σ−1)q + O_D(δq) + O_{D,s,G}(1).

Every anchor-class label at or above q is divisible by q, so T mod q is contained in the reduction of [−M_q,M_q]. In the scope σ<3/2 the forbidden middle block has at least q−2M_q−1 integers, tending to infinity and repeated every q. This rules out a fixed affine lattice: for any step d, select a cut with an omitted block of length ≥d. For a fixed such q, in any integer interval of length N the proportion occupied by T is at most (2M_q+1)/q+q/N. First let N→∞ uniformly over interval starts, then take arbitrarily deep cuts. This proves the density bound.

## 3. Quantified obligation on non-anchor choices

At the same q consider exact signed sums made from the anchor and a specified set B of allowed non-anchor totals. If their union hits all q residues, its residue count gives

    |B mod q| ≥ q/(2M_q+1).

In the critical case this is ≫_D J^(1/r) along the deep-cut sequence above (the asymptotic start may also depend on the gap bound and cutoff). For instance if allowed helper offsets use at most a fixed k≥1 signed labels chosen from a pool of H labels, there are O_k((H+1)^k) totals. Universal residue correction then requires H+1 ≫_{D,k} J^(1/(rk)). This does not constrain arbitrary helper masks enough to rule out mixed-class thickness; it quantifies the failure of any bounded catalogue of offsets.

Diagnostics: 250 exact power-cut identities across three actual base families, plus 13,784 signed-mask residue checks and 1,574 affine-lattice exclusion checks in finite anchor models. Neither finite test is used in the limiting argument. The bridge still missing below 3/2 is a reserve whose distinct primitive classes mix **together** into actual consecutive unsigned intervals while preserving sufficient mass outside.
