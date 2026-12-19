# Exact adjacent-jump factors in exposed-chain sweeps

14 December 2026. Structural working checkpoint for #2255 following #2270. Direct written self-audit; no independent mathematical review or priority claim. Does not establish either unrestricted conjecture.

Use the weighted shuffle law of the [two-chain interface](https://github.com/1337isnot1337/solved-conjectures/blob/1046d1ae0e298328e50ebe4162b1fe3d7f65a61e/results/one-third-two-thirds/INTERFACE-FKG.md). The positive weights are alpha(t) beta(h), where t is the number of A labels after b_1 and h the number of B labels before a_p. If q_i is the probability that exactly i A labels precede b_1, the survival sweep compares successive masses. The following formula makes its injection exact.

For any 1≤i<p, remove a_i from the projected shuffle instance and retain all other order constraints. Consider all legal reduced paths f in which exactly i−1 remaining A labels precede b_1. Give f the positive weight beta(h(f)), with h(f) still referring to a_p. Let K(f) be the number of B labels before a_(i+1); it is at least one. Let r_i be the number of B labels incomparable with a_i. These labels are precisely the initial B prefix of length r_i; the nonemptiness follows from the interface definition. Under the normalized reduced path weight beta(h), put M_i=E[min(r_i,K)]. Whenever q_i>0,

```math
\frac{q_{i-1}}{q_i}
=\frac{\alpha(p-i+1)}{\alpha(p-i)} M_i .
```

**Proof.** In each reduced path, insert a_i after its preceding A label (if present) and immediately before b_1. This is the unique insertion giving i A labels before b_1. It is legal because b_1 is the first B label, all constraints from a_i to B point forward, and the next A label follows b_1. To obtain exactly i−1 A labels before b_1, insert a_i immediately after b_j for any j from one to min(r_i,K), and nowhere else. These are exactly the slots before a_(i+1) that do not reverse a comparable cross pair. No other projected label can lie between b_1 and a_(i+1) besides B labels. In all insertions h is unchanged since a_i is not the last A. The alpha factors are constant within each of the two families, with exposed lengths respectively p−i and p−i+1. Summing and cancelling gives the formula. If the reduced path set is empty, both full-law cells vanish; no quotient is needed. The step i=p is not covered because a_p no longer survives as the end marker.

In particular min(r_i,K)≥1 recovers the previous inequality. If r_i≥2, the right side gains at least a factor 1+Pr(K≥2) under beta-weighting. At the early step i=1 this provides a certificate not requiring full exposure: if alpha(p)/alpha(p−1) times M_1 is at least one, then q_1≤q_0. Hence the first adjacent jump cannot skip the one-third interval, and if it straddles one half, the middle mass q_1 is at most the first exterior mass q_0, so [Peczarski’s triple rule](https://cdm.ucalgary.ca/article/download/62349/46785/178291) applies. Combined with any valid later-step conditions, this removes the early-step exception for the prescribed sweep. A weaker sufficient test is alpha(p)/alpha(p−1) times (1+Pr(K≥2))≥1 when r_1≥2. Neither estimate is asserted to be necessary for other comparisons.

The [prior obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/1046d1ae0e298328e50ebe4162b1fe3d7f65a61e/results/one-third-two-thirds/CROSSING-OBSTRUCTION.md) has r_1=1 and alpha(p)/alpha(p−1)=3/4; the exact ratio q_0/q_1=3/4 follows. Thus the insertion multiplicity identifies precisely what that example lacks, rather than treating it as a disproof of a general balance conjecture. The local formulas apply to bulk sides of arbitrary width. No new computation or exhaustive verification was used. Compare [Peczarski](https://cdm.ucalgary.ca/article/view/62349), [Aires–Chan–Pak–Panova v2](https://arxiv.org/abs/2609.30888v2), and the [restricted width-three preprint](https://hexagonmath.org/2612.00793v1). A remaining research question is which structural hypotheses on the two sides force enough insertion multiplicity at every problematic step.

## A bound from two right-side survival values

Assume r_i≥2, so b_2 is incomparable with a_i and with every later A. Set eta=beta(2)/beta(1)>0 and n=p−i≥1. In each reduced path with K=1, move b_2 left to immediately after b_1. Since b_2 was the second B, only later A labels are crossed, and each is incomparable with b_2. The output is a legal reduced path with K≥2. If b_2 was already before a_p, h and beta(h) are unchanged. Otherwise the old h is exactly 1 and the new h is 2; the output weight is eta times the old weight. For any output there are at most n original slots after a_(i+1) and before b_3 (or the end if no b_3), since each admissible slot follows a different one of the n later A labels. Thus summing weighted preimages gives
```math
\Pr(K\ge2)\ge\frac{\eta}{n+\eta}.
```
For example, at the first jump it suffices that alpha(p)/alpha(p−1) times (1+eta/(p−1+eta)) is at least one. This is a two-sided survival test using only designated prefix and suffix probabilities, not the full reduced law. The estimate is only sufficient; it need not be sharp for actual posets.
