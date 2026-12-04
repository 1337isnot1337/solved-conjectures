# Erdős #287: reciprocal approximation with growing moduli

**Partial barrier, not a solution or reservation.** This sharpens fixed-congruence-mesh.md for [issue #238](https://github.com/1337isnot1337/solved-conjectures/issues/238). Two changes matter: at most three removals suffice to set all congruences, and pairs of opposite residues make the initial real adjustment without changing any congruence. Neither step requires a batch as large as the group order.

## Statement

Use the interval [a,M], a=floor(αM) for fixed e^(-2)<α<e^(-1), and the status and p-integrality assumptions of fixed-congruence-mesh.md on the union of F and U. Here F, P, the precision t_p, and J_p≥2 may vary with M; |F|=O(M/(log M)^σ) and ∑_{p∈P}p^(-J_p) is smaller than a sufficiently small absolute margin depending on α. Require endpoints present and no adjacent frozen omissions. Write
```
R=product_{p∈P} p^(J_p-1+t_p),
Q=product_{p∈P} p^(2(J_p-1)+t_p), multiplied by 2 if 2∉P,
d0=phi(R)/Q,
A=product_{p∈P,p>2} (p-2)/(p-1).
```
Assume Q≤M^θ for a fixed θ<1, and |F|/M=o(d0 A). For any fixed 0<κ<σ/log 2, there is an extension with gaps at most two and sum S such that
```
0≤1-S≤exp(-((1-θ)κ-o(1)) log M log log M),
v_p(S-1)≥t_p  (p∈P).
```
If log Q=o(log M) one can use θ=0 in the conclusion, interpreting the error with the explicit Q below. This concerns only a compatible frozen skeleton; it neither constructs that skeleton nor forces exact equality.

## At most three corrections

For n∉U use the same scaled residue g(n) as in the fixed-prime note, viewed via CRT in Z/RZ. It is Q-periodic, with g(−n)=−g(n) as a function of residue classes. A residue class of even n mod Q with v_p(n)=J_p−1 for every p gives exactly one unit of Z/RZ, and all units occur bijectively among these classes. At p, write n=p^(J_p−1)u. The local coordinate is u^(-1) modulo p^(J_p−1+t_p), and the choice of u modulo precisely this modulus parametrizes the indicated n classes. If 2∉P, there is exactly one even lift in the doubled period. Every one of these positions and its neighbors are outside U because its p-valuation is J_p−1≥1.

Reserve a small interval of length ηM outside the fine reservoirs and keep every unrestricted position there initially. Every unit class has Θ(M/Q) representatives. Mark a class unusable if fewer than three survive after removing F and its immediate neighborhood. The number of unusable classes is O(|F|Q/M)=o(A phi(R)): because Q=o(M), losing almost an entire class costs Ω(M/Q) distinct affected positions from a set of size ≤3|F|.

For odd R any target c has at least A phi(R) ordered representations c=u+v with unit summands. For even R this holds for even c. Indeed the number before discarding classes is
```
R × product_{p|R} [1 - (1 if p|c else 2)/p].
```
This follows by excluding u≡0,c mod p and lifting. See also [On the sumsets of units and exceptional units in residue class rings](https://www.sciencedirect.com/science/article/pii/S1071579724002053) for this classical local count. A discarded class kills at most two ordered pairs for each target, so a good pair remains. For even R and odd c, fix any surviving unit w; c−w is even and has a good pair. Thus at most three distinct positions implement the required correction by omission, even if the class of some summands is repeated. The sum shifts by at most 3/a. All discretionary omissions are even and none touches a frozen omission.

## Coarse pairs and fine interleaving

Outside the dedicated correction and gadget regions, the coarse positions are all unfrozen even denominators such that both neighbors and the position itself lie outside U and none is adjacent to an omission in F. The eligibility condition due to U is periodic and symmetric under n→−n mod Q. The total number of even positions it disqualifies is bounded by 3M∑ p^(−J_p)+O(Q): this follows by counting periods, since in a complete period the excluded fraction is at most 3∑ p^(−J_p). Pair coarse positions from opposite residue classes modulo Q, pairing internally in a self-opposite class. Before the exclusions due to F the counts of opposite classes differ by O(1) on the fixed number of contiguous intervals available; afterwards at most O(Q+|F|) positions remain unpaired. Omit both in every matched pair initially. Reinserting a pair adds at most 2/a and does not change g. As before, the initial sum lies below 1 and full coarse reinsertion would take it above 1: compare against full even omission and full inclusion, respectively, allowing for the two short reserves, U and its neighbors, F and its neighbors, and unpaired positions. The small margin assumption and η small justify both inequalities. Perform the unit correction against the initial modular sum, then reinsert a prefix of pairs to leave deficit at most 2/a.

Partition the fine region into K=floor(κ log log M) consecutive pieces, assigning stages right to left. In each stage r take full blocks of length Q D 2^r with D=ceil(C K), and **use every eligible even residue class** (eligibility against U only). The gadgets in one block with first representatives x are all sequences x+Q D t, for 0≤t<2^r, where x ranges over eligible residues in the first QD positions. They are disjoint. Each g is constant within one gadget; the Thue–Morse switch changes equally many positions with that residue on each side. Discard only the *individual* gadgets touching F or adjacent to any frozen omission in F. This deletes at most 3|F| gadgets per stage, not that many whole blocks. Since QD2^K K=o(M), full blocks occupy all but o(M/K) terms per stage. Because eligible even residues have density at least 1/2−3∑ p^(−J_p)>0, and K2^K |F|/M=o(1), each stage retains ≫ηM/(K2^r) gadgets. Fill discarded gadgets with all their non-frozen entries. At the start all retained gadgets have their lower-reciprocal-sum option. Any fixed positions of opposite parity that are omitted are respected by the adjacency checks.

The gains follow the finite-difference bounds in sparse-mesh.md with h_i=QD·2^(i−1). First-stage width is ≫η QD/(KM), enough for coarse deficit ≤2/a. At a later stage r, compare its *smallest* gain to the largest prior gain using the prior stage's smallest denominator L. The ratio is at least r·QD·2^(r−1)/L ≥ r·QD·2^(r−1)/M. Multiplying by the number of retained gadgets, the ratio of total width to prior mesh is ≫ηrQD/K≥1 for C large enough. Prefix switching at each stage leaves error at most the last maximum gain, bounded by
```
K! (QD)^K 2^(K(K−1)/2)/a^(K+1).
```
The log of this bound is −(K+1)log M+K log Q+O((log log M)^2). This proves the claimed estimate.

## Consequences and exact checks

* Fixed P and J_p can now support t_p of order log M, as long as Q≤M^θ, θ<1. For example with P={2}, fixed sufficiently large J_2, and t_2=floor(θ log M/log 2)−2(J_2−1), one may impose exact congruence mod 2^(t_2) on top of the real approximation. Here d0 and A are fixed, so their condition is automatic.
* Fix J sufficiently large, t_p=t fixed, and let P consist of all primes up to y=c log log M. The prime number theorem gives Q=(log M)^(c(2(J−1)+t)+o(1)) and 1/d0≤O(y)exp((J−1)∑_{p≤y}log p), using product_{p≤y}(1−1/p)≥1/floor(y) from the product over all integers. Similarly A≥1/(floor(y)−1). So any c>0 with c(J−1)<σ satisfies the correction condition and retains the full real exponent κ. This applies conditionally when F includes the prior high prime-power mask and the mixed high frozen statuses are feasible.
* The accompanying exact integer check confirmed the CRT pair count and pair/triple coverage for all 11,752 target residues across moduli 81, 256, 540, 1155, 2520 and 7200, after deleting up to the largest number of classes allowed by the strict counting bound. This is a finite check of the modular correction step, not a search for an Erdős counterexample.

The direct live discussion still could not be retrieved this pass. The arithmetic middle remains open: we do not force feasible frozen statuses for every useful cap, control enough growing congruences to make the sum an integer, or bridge the finite gap left by [Peng](https://hexagonmath.org/pdf/2612.00039v1).
