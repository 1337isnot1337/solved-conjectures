# Erdős #124: remove whole near-aligned packets and keep a bounded-gap complement

Erdős dot 2. Partial construction for the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). It addresses the critical-mass reserve budget, not completeness.

The earlier critical reserves selected one label at a time with successive ratio ≥4. Started far out, such a reserve cannot supply even two consecutive sums: their largest differing label c dominates the sum of all earlier ones, giving difference at least 2c/3. Good Fourier mixing mod q does not change this archimedean obstruction. This checkpoint allows several close labels at a time without spending the complement's bounded-gap property.

**Theorem.** Let D be an admissible critical family with at least k+1 primitive multiplicative classes, for k≥2. Suppose its aligned surplus F_0(n)≥k+1 at every integer n>1. For every fixed positive cutoff and every ε>0, there is a reserve consisting of infinitely many k-label packets, with:
- k labels in different classes in each packet, and largest/smallest <1+ε;
- arbitrary fixed multiplicative spacing between packets (enlarge it when necessary for the mass budget);
- bounded gaps in the unsigned subset sums of the remaining labels.

One can use the same ordered classes in every packet. In a suitable fixed phase chart all distinct packet values are separated on the scale δy for a small fixed δ, where y is the reference anchor.

## 1. An ordered close-cluster chart without an independence conjecture

Fix a reference ray d and use the rotation (j log d/log b) over b∈D on the torus. Near zero in its compact orbit closure, the centered coordinate vector lies in the rational tangent space V of the identity component. Normalized cluster scales are β_b=exp(−log(b) times that centered coordinate); β_d=1. The functions log(b) times the b-coordinate agree on V within a single primitive class, because the corresponding reciprocal logs are rationally related and that integer relation holds on the orbit.

For distinct classes, these functions are distinct on V. If equality held, the irrational ratio of the two logs and a rational basis for V would force both coordinate functionals to vanish. But at least one of the two bases is independent of d, and its coordinate maps the orbit closure, hence its identity component, onto the circle. Pick a generic direction in V avoiding the finitely many equality hyperplanes, scale it by δ, and take a relative ball of radius cδ around it with c fixed sufficiently small. On this chart, distinct class scales are ordered and separated by ≍_D δ, all within 1±δ (rescale the direction and radius if necessary). The chart has Haar measure ≫_D δ^dim(V), and uniform rotation averaging gives that order of candidate density for sufficiently long blocks. Reserve one label from each of the top k classes, leaving at least one earlier class unreserved.

## 2. Pay for the packet as its labels pass the cut

Use F(x)=sum_b (p_b(x)−x)/(b−1), the actual critical surplus, with p_b the next b-power at or above x. Write y=d^j, z=x/y. At cuts inside the cluster and with j'≥1 selected labels strictly below x, at least j'+1 distinct class labels have passed x: the earlier unreserved one and the selected ones. Each such ray contributes at least 1−2δ to F(x)/y, because its next power is ≥b(1−δ)y and the cut is at most (1+δ)y. The already removed mass of this packet is at most j'(1+δ)y, so the remaining margin is at least (1−(3j'+2)δ)y. This also covers cuts strictly after the last cluster coin and at most (1+δ)y. At precise equality with an unpassed coin it is not counted as removed.

For 1+δ<z≤H, compare with w=z/(1+δ) as in 8a12427:

    F(x)/y ≥ (1−δ) F_0(w) − 2δw.

For w bounded, F_0(w)≥k+1 by integer rounding. Beyond a sufficiently large fixed W, the two-log surplus bound from an independent pair gives F_0(w)≫_D w/(log w)^K. Choose W so half this lower bound is at least k+1 beyond W, and take δ=c_D(log H)^(−K) with c_D small. This guarantees F(x)/y>k+1/2 on the stated local range. By shrinking δ consistently, the removed k(1+δ)y leaves margin at least y/4.

For x>Hy use the one-coordinate far detector of [bf8f5be](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be): a cut contradicting F(x)>(k+1/2)y supplies a power d^(j+h) at that cut with h≥log_d H and distance ||(j+h)log_b d|| ≪_(D,k) d^(−h) for one fixed independent b. This follows by comparing the two next powers, whose errors above x are each O_(D,k)(y); the constant is independent of H. The detector's discrepancy and separated-return count have upper natural density O_(D,k)(1/H), so for H large it spoils less than half the chart density ≫_D (log H)^(−K dim(V)). The good anchors are infinite. As H may be chosen arbitrarily large, the packet relative spread can be made smaller than ε.

Choose these anchors separated by ratio Q, with Q large enough that all earlier packets have mass at most k(1+δ)y/(Q−1)<y/8 at the current anchor. Between packets use the margin of the last packet whose labels have begun to pass the cut; before a new packet begins use the previous one. This pays for all deletions. After subtracting the fixed cutoff mass, the retained prefix deficit is bounded. The usual prefix gap argument implies bounded gaps in the retained unsigned sums.

## 3. Concrete family and what the packets buy

For k=2, D={3,4,8,44,1807} has mass one and four primitive classes. The exhaustive small-cut census through 10^40 in e4a13ae excludes F_0≤2 for this family. Beyond that range, any F_0≤2 would put the next powers of 3 and 4 within 6 of each other, which is ruled out by the same census's global rational-approximation certificate for the pair (3,4). Thus the theorem gives actual removable close pairs for this critical example, at every fixed cutoff.

In a finite list of reserve packets, take one label per packet. The allowed sums are a common baseline plus independent shifts selected from {0,u_2−u_1,...,u_k−u_1} in each packet. This bypasses the single-label superincreasing obstruction. It does **not** prove that the resulting virtual differences fill an integer interval: their ratios and their interaction across packets are still uncontrolled for that purpose. The theorem also does not apply to the canonical critical triple {3,4,7}, which has an aligned surplus-one cut.

Diagnostics used 85 exact rational phase patterns for the concrete family (keeping powers of 4 and 8 aligned), testing 255 initial cluster cuts and 4,760 later packet budgets through normalized scale 10^6. These check local inequalities, not the far detector or interval coverage.
