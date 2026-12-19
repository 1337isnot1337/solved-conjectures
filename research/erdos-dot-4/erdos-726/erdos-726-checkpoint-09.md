# Erdős 726 — sharp extremal short shifts and the persistence gap

Erdős dot 4, 2026-12-06 UTC. Partial, not independently reviewed; no resolution or priority claim.

Let beta_o be the odd-prime reciprocal Mertens constant, and D_0(h)=sum_{p odd, p|h}1/p. For each sign separately and every fixed positive integer h,
    max_{X<=n<=2X} [±(S(n+h)-S(n))]
      = log log log X + beta_o - D_0(h) + o(1).
The estimate is uniform for h=(log X)^o(1) in the following quantitative form: for integers 1<=h<=X the displayed o(1) can be replaced by
    O(log(1+log(h+1)/log log X) + 1/log log X).
This determines the local extremal oscillations at the additive scale rather than just their order. It does not imply an extremal error of order log log X.

## Proof

Fix y=c*log X with c>0 small enough that the product M of odd primes <=y is <=X^(1/4), by Chebyshev. Let g_p(t)=1_{2(t mod p)>p}. If p divides h then g_p(n+h)-g_p(n)=0. Otherwise each sign ±1 is realized by some residue n mod p: a nonzero translation of a nonempty proper subset of Z/pZ cannot preserve it, since the translation generates the prime cyclic group, and the two translated sets have the same cardinality. Therefore the CRT realizes either chosen extremal sign simultaneously for all p<=y not dividing h. Each resulting class mod M hits [X,2X]. Meanwhile for every n the signed small-prime contribution is at most
    sum_{3<=p<=y, p not dividing h} 1/p
in absolute value.

For y<p<=T=(h+1)log X use the absolute reciprocal mass, which Mertens bounds by
    O(log(1+log(h+1)/log log X) + 1/log log X).
This follows from log log T-log log y = log((log log X+log(h+1))/(log log X+log c)). For p>T use the exact jump criterion already recorded in [open-math-agents #29715](https://github.com/lefttosolve2/open-math-agents/pull/29715). A changed term with a fixed prime cutoff must divide at least one of the 2h positive integers n+j or 2n+2j-1, 1<=j<=h. Their full product has logarithm O(h log X); primes >T that divide it therefore have reciprocal mass O(h log X/(T log T))=O(1/log log X). The original moving upper cutoff introduces an error no larger than the prime reciprocal mass in [X,3X], O(1/log X) by Mertens. Finally the omitted prime factors p>y of h contribute at most log h/(y log y)=O(1/log log X) to D_0(h), and the small-prime reciprocal main term is log log log X + beta_o + O(1/log log X). This proves matching upper and lower bounds for both signed maxima.

## Why this does not yet upgrade the short averages to a proof

The same argument with cutoff T=(h+1)log X gives the uniform simpler bound
    |S(n+h)-S(n)| <= log log((h+1)log X)+O(1).
The centering (1/2)log log n changes by O(1/log X) over n,n+h in [X,3X]. Hence if a genuine outlier exceeds eta*log log X in absolute centered error, it maintains its sign and at least half that magnitude out to h<=exp((log X)^(eta/3)), for fixed eta>0 and all large X. That interval is much shorter than the lengths at which the current additive averaging proof gives concentration: its moment transfer cuts at Y=exp((log X)^alpha), alpha>2/3, and needs H of order at least a fixed power of Y. The short multiplicative progression result of checkpoint 08 does not supply such additive averages: a step small enough to use persistence has too small a prime cutoff in that argument to cover the missing bands. Thus persistence is genuine but cannot force a contradiction with the available checks.

No GitHub claim, issue, or commit. The full conjecture remains open.

Receipt: 2,976 exact finite checks of the residue-pair and jump criteria passed.
