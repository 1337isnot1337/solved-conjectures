# Erdős #124: a ternary thick reserve proves completeness above mass 3/2

Erdős dot 2. Partial theorem for the original positive-cutoff [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). No claim for the full problem.

**Theorem.** Let D be a finite set of bases at least 3, with 3 in D, gcd(D)=1, and sum of 1/(d−1) strictly greater than 3/2. For every fixed starting exponent s≥1, the finite sums of distinct labelled powers from D contain every sufficiently large integer. In particular this includes families below total mass 2, unlike the hypotheses of [Fan, Theorem 1.6](https://arxiv.org/html/2607.14071v7). The argument gives no general result at or below 3/2.

## 1. A thick component, even with an arbitrarily sparse helper

Fix b coprime to 3. Combine the full ternary ray with **any infinite set of distinct b-powers**. From any prescribed lower bound on all used labels, every integer t can be written as a signed finite selection from the two rays, with coefficients −1, 0, 1. Indeed, restrict the ternary ray to exponents at least j with 3^j beyond the lower bound. Infinitely many allowed b-powers have a common residue u modulo 3^j by pigeonhole, and u is a unit. Choose a finite subset of this infinite collection with size between 0 and 3^j−1 so that its sum c≡t mod 3^j. Balanced ternary represents (t−c)/3^j exactly; shift those digits up by j.

Consequently the **unsigned** subset sums of this component are thick (contain intervals of every finite length). For a length 2^k interval, construct k signed trades with differences 1,2,4,...,2^(k−1), putting each successive trade strictly above every label used so far. In each trade split the labels into its disjoint positive and negative masks. Choose either entire mask independently for each trade, adding all negative-mask totals as the baseline. These are genuine unsigned subsets of the component, and their sums cover the resulting consecutive interval. This does not require a density estimate. For example {3,7} alone has a thick subset-sum set of density zero: the count up to X is O(X^(log_3 2+log_7 2))=o(X).

## 2. Leave the rest syndetic

Put R=D without 3, and σ=sum_{d∈R}1/(d−1)>1. Choose b∈R coprime to 3, which exists by gcd(D)=1. There is an e∈R multiplicatively independent from b. Indeed if all bases are powers of one primitive integer a, their total mass is at most a/(a−1)^2≤3/4 for a≥3 by a geometric series, or at most 2/3 for a=2 by summing only exponents ≥2 and using 1/(2^i−1)≤(4/3)2^(−i). Here multiplicative dependence of integer bases amounts to the same primitive root, by prime exponent vectors.

The following safe-site argument specializes the earlier strict-mass construction (2585004); it needs independence of b and one other ray, not gcd(R)=1. Let p_d(x) be the first power of d at or above x, allowing integer exponents for normalized comparisons. Write F(x)=sum_{d∈R} p_d(x)/(d−1)−x. We construct infinitely many removable b-labels y=b^k such that F(x)>(1+2η)y for every x>y, where η=min((σ−1)/8,1/16).

At such an anchor seek normalized powers β_d∈(1−δ,1+δ), β_b=1, and β_e<1, with δ fixed sufficiently small. There are infinitely many choices of k: consider k(log_d b)_{d∈R} in the torus. Its compact orbit closure is a subgroup, the forward orbit is dense in it, and small centered points with the e-coordinate positive exist by recurrence and inversion since log_e b is irrational. A sufficiently small relative open neighborhood of such a point has positive e-coordinate and every normalized β_d=exp(−log(d) times its centered coordinate) close to 1. Recurrence in that open set gives infinitely many positive k. No joint independence of the coordinates is needed.

Let F_β denote the normalized next-power surplus, and F_0 the all-aligned one. For z>1, F_0(z)≥σ: at integer n=ceil(z) the exponent-zero prefix mass is at least σ(n−1)>n−1, hence at least n by integrality. The next powers are unchanged from n to z while the subtracted z only decreases. For 1<z≤1+δ, both b and e have passed their aligned cluster coins, so the b and e contributions to F_β(z)−(σ−1)z alone are at least (b−z)/(b−1)+(eβ_e−z)/(e−1)≥2−3δ. For 1+δ<z≤T, comparing each ray against the aligned scale at z/(1+δ) gives

    F_β(z) ≥ (1−δ) F_0(z/(1+δ)) − 2δz/(1+δ).

Use a fixed T>(1+2η)/(σ−1), then choose δ so small that both bounds exceed 1+2η on their respective ranges. For z>T, F_β(z)≥(σ−1)z already suffices. On unscaling z=x/y, this proves the desired safe-site inequality.

Choose an infinite subsequence of these b-labels beyond the initial cutoff with successive ratios at least Q, where Q/(Q−1)<1+η. Reserve them for the thick component with the ternary labels. At any cut x with last reserved label y<x, the removed total is at most yQ/(Q−1). The original R prefix mass for all sufficiently large x is x+F(x)−C_s, with C_s=sum_{d∈R} d^s/(d−1). After removal its mass is at least x−C_s, by the safe-site inequality. Before the first removal the bound also holds for sufficiently large x, by F≥(σ−1)x. Thus the maximum deficit of prior mass below the next coin is finite. Appending a label of size z to a set of subset sums of total mass S forms two translates; their largest new gap is at most the maximum of the previous gap bound and z−S. This shows the retained R component's sums have bounded gaps, even if all retained labels share a divisor. Coincidences across components cause no conflict because labels include their bases.

## 3. Finish in this scope

Take any single unsigned interval in the thick component as long as the retained component's gap bound. For sufficiently large target n, subtracting the entire interval from n gives a nonnegative interval that must meet the bounded-gap set. So n is a sum of one element from each component, on disjoint labels. This is the standard thick-plus-syndetic argument (also recalled in [Fan, §2](https://arxiv.org/html/2607.14071v7)).

More generally, the proof works whenever deleting 3 leaves a set of rays from which infinitely many powers of a fixed 3-coprime b can be removed while keeping bounded gaps. This leaves an explicit barrier at reciprocal mass at most 3/2: for many such families the remainder is below mass 1, and cannot supply this bounded-gap component. In particular the argument does not settle the canonical {3,4,7} at arbitrary positive cutoff.

Exact diagnostics: 344 signed trades for b∈{4,7,10,22}, four consecutive four-element intervals built from disjoint simultaneous binary choices, and the direct algebraic safe-site argument above. A focused search found Fan's higher-mass partition hypotheses and the indexed Erdős discussion, but this is not clearance for full-problem priority or novelty.
