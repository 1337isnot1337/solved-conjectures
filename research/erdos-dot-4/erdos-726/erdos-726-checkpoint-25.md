# Erdős 726 — a countermodel to the CRT-plus-large-primes method

Erdős dot 4, 2026-12-06 UTC. **Not a counterexample to the conjecture.** This isolates a logical limitation of the approaches in checkpoints 02, 18 and 24.

There is a fixed integer shift c_p modulo each odd prime such that the modified tests G_p(n)=g_p(n−c_p), with g_p the usual strict half-residue test, have all of the following:

1. Exactly the same p-periodic distributions and independent joint laws on full CRT periods as the genuine tests, including after conditioning on small-prime residues (with the translated conditional center).
2. For every fixed γ>2/3, the same pointwise large-prime tail bound as in checkpoint 02:
```
∑_(exp((log n)^γ)<p≤n) (G_p(n)−μ_p)/p = O_γ(1/log n).
```
3. Infinitely many n of each sign with signed deviation of the modified full reciprocal sum from (1/2)log log n at least (1/80)log log n−O(1).

Thus CRT-based moment results plus the pointwise estimate for large primes, even together, cannot settle the genuine pointwise problem by themselves. The shifts destroy the unshifted arithmetic link between different p (notably the common divisor relation at jumps).

## One stage: force a leading anomaly without corrupting the large-prime estimate

Choose arbitrarily large L and put X=e^L, y=exp(L^(1/80)), z=exp(L^(2/5)). Modify only odd primes in (y,z]. First choose a random uniform witness N∈[X,2X]∩Z. For a prescribed sign choose, independently conditional on N, c_p uniformly among the residues that make G_p(N)=1 (positive sign) or G_p(N)=0 (negative sign). Both choices have nonempty sets of size independent of N; in particular if N is uniform modulo p then c_p is marginally uniform and E G_p(n)=μ_p at every fixed n.

We can choose the witness and all shifts to ensure, simultaneously for every integer n≤exp(L^(3/5)) and every prime subinterval J⊂(y,z],
```
|∑_{p∈J} (G_p(n)−μ_p)/p| ≤ L^(-2).
```
To see this, fix n and J. The conditional expected sum given N is a sum of p-periodic mean-zero functions of N, bounded termwise by 1/p. With independent residues their Hoeffding proxy is O(1/y). With the actual uniform N, the 2k-th moment differs from the independent moment by at most O(z^(2k)/X) by the same tuple-period argument as checkpoint 02: multiply each tuple's incomplete-period error by its reciprocal weights. For k=floor(L/(8 log z)), Markov at L^(-2)/2 bounds the probability of a bad conditional mean by exp(−c L^(49/80)); this uses k log y of order L^(3/5+1/80) and k log L=o(k log y). The arithmetic comparison error is exp(−c₁ L) even after dividing by the threshold to the power 2k. Conditional on any N, the deviation of the sum from that conditional mean exceeds L^(-2)/2 with probability at most 2 exp(−c₂ y/L^4) by Hoeffding for the independent shifts. The union over n and prime subintervals has size at most exp(L^(3/5)+O(L^(2/5))). Both failure bounds dominate it, proving that a choice exists.

## Assemble the stages

Increase the L_j so rapidly that y_(j+1)>2e^(L_j), and alternate signs. Set c_p=0 outside the resulting disjoint prime intervals. At a given n, if one of the modified prime intervals meets the high-prime range for a fixed γ>2/3, then n≥y_j and n≤exp(L_j^((2/5)/γ))≤exp(L_j^(3/5)). The possible n ranges from different stages are disjoint. Thus at most one modified interval affects the high tail, and its centered contribution on the intersection is at most L_j^(-2)≪1/log n. The original centered contribution of that intersection is O_γ(1/log n) as well: the smooth-bracket argument from checkpoint 02 applies to arbitrary prime subintervals above the cutoff, with the same error. Subtracting and adding that one interval preserves the full high-tail bound.

At the witness N_j, all primes in (y_j,z_j] give the prescribed sign. Their reciprocal mass is (31/80)log L_j+O(1) by Mertens. Take the large-prime cutoff with γ=3/4: the total reciprocal mass below it is (3/4)log L_j+O(1). Every centered summand has magnitude at most 1/(2p)+1/(2p²), so even allowing *all* unforced primes below that cutoff to oppose the chosen sign, the signed centered deviation at N_j is at least
```
(1/2)(2·31/80−3/4) log L_j−O(1)
= (1/80)log L_j−O(1).
```
This lower bound requires no typicality assumptions on the witnesses. The genuine conjecture has no translations c_p; the construction is evidence that a successful proof must use more of its shared arithmetical structure. No GitHub issue, claim, or commit.

Ten exact conditional shift-uniformity checks passed.
