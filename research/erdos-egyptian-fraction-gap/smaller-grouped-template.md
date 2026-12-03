# Erdős #287: smaller grouped affine templates

**Partial result. This improves the height estimates for the combinatorial template, not the current end-to-end bound or the conjecture.** Compare [Peng, Lemma 2.2 and §6](https://hexagonmath.org/pdf/2612.00039v1#page=3), on [issue #238](https://github.com/1337isnot1337/solved-conjectures/issues/238). The requirement that every positive pair difference divides both members is equivalent to gcd(a_i,a_j)=|a_i−a_j|. Without the imposed geometry, such sets are old: see [OEIS A213918](https://oeis.org/A213918) and the original construction by Steven Alexis Gregory in the [2017 discussion](https://math.stackexchange.com/questions/2099305/are-there-arbitrarily-large-sets-s-of-natural-integers-such-that-the-differenc). The improvement below concerns grouped geometry and size bounds together.

## Lemma

For large k and any G dividing k, there are 0<a_1<⋯<a_k and S>0 such that every difference divides both endpoints, and for vertices in groups g<g' of size k/G,
```
|(a_j-a_i)/S - (g'-g)| < 10^(-4).
```
Writing H=max a_i and D=lcm(a_i), one can ensure log H=O(k^5/log k) and log D=O(k^6/log k). Peng's displayed bounds have orders k^8 and k^10, respectively (in logarithms of the same quantities), without needing either improvement below.

## Proof

Fix P=ceil(C k^3/log k) for a sufficiently large absolute constant C. For each prime p≤P put E_p=ceil(k/(p−1)). At a fixed p give the first p−1 indices valuation 0 with distinct unit residues mod p, the next p−1 valuation 1 with distinct first nonzero digits, and so on. Realize the chosen digit and zeros below it by a fixed residue modulo p^(E_p). Thus if p^e divides a difference, p^e divides both endpoints: distinct valuation gives the lower valuation to the difference, and equal valuation has distinct first nonzero digit. Let Q0=product_{p≤P} p^(E_p). The Chinese remainder theorem specifies a class for each index mod Q0. Chebyshev's elementary prime estimate and partial summation give
```
log Q0 ≤ θ(P)+k sum_{p≤P} log p/(p−1) = O(P+k log P).
```

Set T0=10^6 k, let v_i=T0*g+j for local index j starting at 0, and let V=GT0+2. Independently choose h_i uniformly from the relevant class in [S0(v_i+1), S0(v_i+1)+S0/100], where S0 is an integer sufficiently large constant times C Q0² V k³. These intervals put all h_i in [1,H0], H0≤S0 V. Set S=S0 T0. The error in normalized intergroup differences is at most (k/G+1)/T0 <10^(−4).

For two disjoint edges, call the event that some p>P divides both differences bad. For each p the chance is at most (1/p+1/L)^2, with L=floor(S0/(200Q0)); the step Q0 is coprime to p and the endpoint choices on disjoint edges are independent. Only p≤H0 can divide a difference. Summing gives at most
```
2 sum_{p>P} p^(-2) + 2H0/L² = O(1/(P log P) + Q0² V/S0).
```
The prime tail follows by summing dyadic intervals with Chebyshev's prime-counting bound. The event shares variables with at most 12 binomial(k−1,3)≤2k³ others; events on disjoint variable sets are independent. The symmetric Lovász local lemma therefore avoids every bad event, taking C large (see the general local lemma in [Moser–Tardos, Theorem 1.1](https://arxiv.org/abs/0903.0544)). This step only forbids common large-prime divisibility on **disjoint** edges, rather than forcing every large prime to belong to a unique edge.

Let QΔ=lcm of all positive differences of the h_i. To find a common shift u that makes both endpoints of every edge divisible by its difference, prescribe u≡0 at the p-part of QΔ for p≤P. For p>P choose an edge attaining the largest p-valuation E of a difference, and prescribe u≡−h_i mod p^E at either endpoint of that edge. Every other difference divisible by p belongs to an edge sharing a vertex with this chosen edge, so the single congruence satisfies every required lower p-power there. The CRT gives 1≤u≤QΔ. Set a_i=u+h_i. Since log H0=O(P+k log P) and QΔ≤H0^[k(k−1)/2], we get log H=O(k^5/log k). Also log D≤k log H.

## Elementary lower bound

For any such positive set, geometric or not, fix p. At each common valuation there can be at most p−1 terms: two terms with equal first nonzero p-adic digit would have difference with strictly larger valuation, a contradiction. The smallest possible sum of valuations is therefore at least k²/(2(p−1))−k/2, obtained by filling the initial levels in order (the formula drops a nonnegative rounding term). This gives
```
log H ≥ (1/k) sum_i log a_i
      ≥ (k/2) sum_{p≤k} log p/(p−1) − θ(k)/2
      = (k/2) log k − O(k).
```
The last line uses the standard prime Mertens estimate. Likewise log D≥sum_{p≤k}(ceil(k/(p−1))−1)log p ≥ k log k−O(k). This does not determine the optimal height.

## Scope and exact experiment

The improvement lowers the height cost of setting up the forms and of Peng's **arithmetic-only** exclusion check: the cofactor cap in Lemma 2.3 is at most H, and the sufficient inequality M>H · lcm(1,…,H) · sum_{j≤H}1/j follows by monotonicity, so its log-log threshold is O(log H). It does not lower the analytic starting point: [Theorem 5.1 and (8)](https://hexagonmath.org/pdf/2612.00039v1#page=10) still explicitly require the scale lower bound and a factor involving k^8 independent of H,D. No change to the theorem's complete stated cutoff is claimed.

The accompanying BigInt examples used much smaller prime cutoffs than the theoretical guarantee. Instead of relying on probabilistic acceptance, the code combines the actual congruences by generalized CRT and checks every resulting edge exactly. At k=4,6,8,12,16 it validated all 235 pair divisibilities and all applicable grouped-distance inequalities. This is a check of the template and CRT, not prime-hit detection. The direct Erdős discussion still failed retrieval; the primary preprint and the older gcd-difference formulation were checked.
