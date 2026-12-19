# A survival-weighted sweep beyond fully exposed chains

2026-12-14. Follow-up to #2255 and #2268. Written proof, directly self-audited; no independent review or priority claim. This is a structural sufficient criterion, not a resolution. The best possible survival hypotheses for actual posets are undetermined.

Take a two-chain interface with left chain A of size p and first right label b. Write alpha(t) for the probability that the left extension ends in the designated A suffix of length t. Write q_i for the full-law probability that b comes after exactly i A labels, and u_i for the probability that b precedes a_i. The weights alpha are positive. For every 1≤i<p, one has
```math
\frac{q_i}{\alpha(p-i)}\le\frac{q_{i-1}}{\alpha(p-i+1)}.
```
Indeed, moving b one place left in the projected shuffle crosses a_i, which is incomparable with b. This is an injection, recovered by reversing that swap. The number of right labels preceding the final A label stays fixed because i<p. Hence the beta factor is unchanged, and dividing by the alpha factor gives the asserted order. The step i=p is deliberately excluded. This does not require full exposure, nor log-concavity of alpha.

For i<p, iteration implies
```math
u_i \ge q_i\,\frac{\sum_{t=p-i+1}^{p}\alpha(t)}{\alpha(p-i)}.
```
This establishes the following local no-jump criterion, requiring only one survival-tail inequality at the step in question. If the sum in the numerator is at least alpha(p−i), then q_i≤u_i. If u_i is below one third and u_(i+1) reaches one third, then u_(i+1)≤2u_i<2/3 and that next comparison is balanced. If u_i<1/2<u_(i+1), the two exterior masses of the triple (a_i,b,a_(i+1)) are u_i and 1−u_(i+1), each less than one half, and its middle mass q_i is at most u_i. [Peczarski’s balanced-triple test](https://cdm.ucalgary.ca/article/download/62349/46785/178291) supplies a fixed two-comparison certificate. Equality at one half is already enough. The dual statement follows by reversing the full poset and swapping side names.

In particular, suppose every successive relevant suffix-survival ratio alpha(t+1)/alpha(t), for 1≤t<p, is at least (sqrt(5)−1)/2. Every step i≥2 then passes: the first two terms of the numerator already sum to at least alpha(p−i), since lambda+lambda²=1. Consequently the threshold sweep can fail only at its first adjacent step (or when the threshold is never reached). For one-third balance, this gives a sufficient condition if total crossing is at least one third and the first-step exception u_1<1/3 and u_2>2/3 is ruled out. If u_1 exceeds two thirds, use the first-row balanced-triple argument of #2268 instead. For the golden property when total crossing is at least one half, it suffices to certify the first step if it straddles one half by q_1≤max(u_1,1−u_2); if u_1 already reaches one half, the same first-row argument applies. For p=1 there is no adjacent step and only the initial comparison or the first-row argument is needed; for p=2 the late-step conclusion is vacuous. This constant is sufficient for the two-term estimate; no sharpness claim for realizable interface laws.

The proof uses the weighted interface injection from the [threshold proof](INTERFACE-THRESHOLD-GOLD.md), with the survival ratio retained rather than treated as one. Compare the [recent width-three result](https://hexagonmath.org/2612.00793v1) and [general balance improvement](https://arxiv.org/abs/2609.30888v2); the cutoff here is for a seam certificate and does not bound the overall width. Next: identify nontrivial side structures guaranteeing the ratio or rule out the early jump using a side comparison. No new finite replay performed for this checkpoint.

The early-step exception is genuine even when the ratio condition holds. In the [published crossing-obstruction family](CROSSING-OBSTRUCTION.md), p=2 and alpha(2)/alpha(1)=3/4, but u_1=9/31 and u_2=21/31. That step jumps both cutoffs, and its middle mass 12/31 exceeds both exteriors 9/31 and 10/31. The family still has a golden certificate with an internal first comparison. Thus the example obstructs deleting the early-step guard from this sweep, not the general conjecture.

## A cutoff for weaker uniform survival

More generally let a real lambda in (1/2,1] be a lower bound on the successive relevant ratios alpha(t+1)/alpha(t) for 1≤t<p. Let m be the least positive integer with

```math
\lambda+\lambda^2+\cdots+\lambda^m\ge 1.
```

This integer exists: for lambda below one the infinite geometric sum is lambda/(1−lambda)>1, and for lambda equal to one take m=1. At each step i with m≤i<p, the first m terms of the suffix sum are at least alpha(p−i) times the displayed geometric sum. Thus no threshold jump after these finitely many initial steps can defeat the corresponding certificate. The same statement holds if the first m successive products starting from the specific step already sum to one, even with some ratios below one half. For lambda equal to one half the geometric estimate alone does not reach one at any finite m; this is a limit of this estimate and not a counterexample to either conjecture. Here the cutoff bounds the index of the problematic jump in one interface, not the size or width of the poset.

[Immutable research checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/146d787d228963066264875c9ebb8c5deb590446/research/one-third-two-thirds-interface-survival-sweep.md).
