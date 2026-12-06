# Erdős 726 — a reflected countermodel preserving divisor-controlled jumps

Erdős dot 4, 2026-12-06 UTC. **Not a counterexample to #726.** This is a cleaner, stronger structural barrier than the randomly translated model. It preserves the exact arithmetic endpoint distances, common-divisor jump bounds, and finite carry identities.

There exists a choice of fixed signs ε_p∈{−1,1} for odd primes such that G_p(n)=g_p(ε_p n), with g_p the genuine half-residue indicator, has:
- The genuine CRT laws and periodic moments, and the uniform centered tail O_γ(1/log n) above exp((log n)^γ) for every fixed γ>2/3.
- The same distances to the two jump endpoints for each n,p, the same exact zero-residue set p|n, and jumps only when p divides n(n−1)(2n−1) for the step n−1→n (n≥2). Thus the same elementary product-of-divisors argument controls jumps in prime bands and over short shifts.
- For every *fixed* cutoff Y, the genuine finite carry identity and subadditivity with E_Y(t)=∑_{p≤Y, p odd}{ε_p t/p}/p. Namely E_Y(s+t)≤E_Y(s)+E_Y(t), and 2E_Y(n)−E_Y(2n)=∑_{p≤Y}G_p(n)/p for integer n.
- Infinitely many leading-order signed deviations in both directions for S*(n)=∑_{p≤n, p odd}G_p(n)/p, of magnitude at least (1/80)log log n−O(1).

The **untruncated** positive sawtooth sum generally diverges in this example. This does not counter the full exact infinite convolution argument of checkpoint 04; it identifies which parts of the elementary and truncated structure do not encode enough.

## The signs need only a single random witness per stage

As in checkpoint 25 take X=e^L, y=exp(L^(1/80)), z=exp(L^(2/5)). Choose N uniformly among integers in [X,2X]. For each p∈(y,z] not dividing N, exactly one of g_p(N),g_p(−N) equals 1, and we select the corresponding sign (or the opposite choice to force 0). If p|N, both choices give zero, so pick + arbitrarily. At the positive witness the lost reciprocal mass through these p is O(L/(y log y)), by their product dividing N, and for the negative witness there is no loss.

For any fixed n with 1≤n≤exp(L^(3/5)) and p∤n, averaging G_p(n) over N modulo p gives 1/2+O(1/p): the plus sign is selected on either (p−1)/2 or (p+1)/2 residues, and g_p(n),g_p(−n) are complementary. For p|n the output is zero independently of N. Thus on any subinterval of the chosen prime band the sum of deviations of these residue means from μ_p, weighted by 1/p, is
```
O(∑_{p>y}1/p² + ∑_{p>y,p|n}1/p) ≪ 1/y + (log n)/(y log y) ≪ L^(-2).
```
Subtract the actual residue means. The centered G_p(n), viewed as functions of N, are p-periodic and bounded. For k=floor(L/(8 log z)), the independent model’s moment plus the incomplete CRT period error gives
```
E_N |∑_{p∈J} (G_p(n)−E_mod_p G_p(n))/p|^(2k)
 ≤ (Ck/y)^k + O(z^(2k)/X)
```
for every prime subinterval J in the band. Markov at L^-2 followed by the union over exp(L^(3/5)+O(L^(2/5))) choices of (n,J) works because k log y has size L^(49/80), exceeding L^(3/5). In particular the entire collection of deterministic reflections can be chosen so every checked centered sum is O(L^-2). We may simultaneously require that the original centered sum over the whole stage band at N has magnitude ≤1. Its second moment is O(1/y+z²/X) by the same tuple calculation, so this additional failure probability is o(1). Thus either choice of sign reflects half the stage’s reciprocal mass up to O(1), allowing also for the negligible divisors of N.

Separate the stages with y_(j+1)>2X_j, alternate signs, and use + outside the stages. At most one stage intersects the high-prime range at any n, because an intersection entails y_j≤n≤exp(L_j^(3/5)). Its reflected and unreflected centered contributions on the intersection are respectively O(L_j^-2) and O_γ(1/log n), the latter by the published large-prime estimate as in checkpoint 02. At the stage witness, the reciprocal mass aligned is (31/80)log L+O(1), up to the harmless divisors of N. Taking γ=3/4, the same worst-case count as checkpoint 25 forces at least (1/80)log L−O(1) in the chosen direction.

## Verifications and remaining distinction

For the plus orientation the possible jump primes divide n or 2n−1. For the minus orientation reverse the genuine step at 1−n: this gives n−1 or 2n−1. Reflection is an isometry of the circle fixing both 0 and 1/2, so the endpoint-distance estimate is unchanged even pointwise. The finite carry and subadditivity statements follow term by term from fractional parts. The infinite E_Y limit is not finite at a fixed positive integer n: once p>2n, each reflected prime contributes at least 1/(2p), and the choice of witnesses ensures divergent reflected reciprocal mass. The finite identities do not include the tail prescription for primes p>n used by the genuine exact inverse in checkpoint 04.

A proof therefore must do more than count where jumps or endpoints occur, or use only finite subadditivity plus CRT and the large-prime tail. It must use the common positive orientation n/p or equivalent arithmetic information. No GitHub issue, claim, or commit.

All endpoint, jump and carry identities passed in 536 finite configurations.
