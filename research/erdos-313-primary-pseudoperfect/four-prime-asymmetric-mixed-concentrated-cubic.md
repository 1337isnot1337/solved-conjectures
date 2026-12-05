# Concentrated outside-gap repetitions: fixed-core bounds and a cubic reduction

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This concerns only the even-seed (1,2,2,2) polynomial extension construction. It does not resolve the infinitude question.

Allow the balanced and all-bad gap allocations of [the previous note](four-prime-asymmetric-multiple-balanced-gap-bound.md), and also allow concentrated two-bad primes outside the gap (the case j≥a in [the two-denominator classification](four-prime-asymmetric-two-denominator-core-bound.md)). No crossing or complementary allocations are allowed here. All valuations still agree indexwise at the two endpoints. Fix the oriented squarefree core S. Both endpoints have the form C_i=w_i c_i, E_i=w_i e_i, with c_i,e_i the simple-prime allocations. The gap and all the nonconcentrated factors still have the same finite bounds as before: a concentrated prime is outside d and is a unit in the local argument at every other prime. The stripped endpoint ratios remain c_i/e_i. Fix one of these finitely many nonconcentrated records; write
```
U_i = product of l^a over concentrated primes with good index i,
Z = U_1 U_2 U_3,
C_i = C0_i U_i², E_i = E0_i U_i²,
A_i = A0_i Z/U_i .
```
The U_i are pairwise coprime. The coefficientwise divisibility d q_i - D ≡ 0 (mod l^(2a)) in the concentrated case gives l^(2a) | K_i at its good index (A_i is an l-adic unit there). Thus K_i=H_i U_i², with H_i a positive integer. Both derivative moments now become linear in these three integer H_i, independently of the U_i. For example they give
```
0 < H_i < (C0_i/d) (sum_j E0_j/C0_j - 3).
```
(The reflected side offers a second bound.) If the displayed sum minus 3 is nonpositive there are no solutions. Consequently there is only a finite list of H triples for each nonconcentrated record.

Set s_i=H_i/A0_i>0, x_i=K_i/A_i=s_i U_i³/Z. The leading equation sum 1/(1+x_i)=1 is equivalent, by expanding, to x_1 x_2 x_3=2+x_1+x_2+x_3. Hence the exact remaining leading equation is
```
s_1 U_1³ + s_2 U_2³ + s_3 U_3³ = (s_1 s_2 s_3 - 2) U_1 U_2 U_3.
```
No auxiliary hypothesis on the number of concentrated primes at a single index is needed.

**Finiteness if concentrated primes miss any index.** If some U_i=1 and V=max U_i then Z≤V². For an index j with U_j=V, the positive equation gives s_j V³≤(s_1s_2s_3-2) V², bounding V independently of all the primes or powers in it. This proves a fixed-core finite search even with arbitrarily many concentrated primes, provided they occur on at most two good indices. The other partial restrictions and the full coefficient check still apply to every survivor.

**If all three indices are occupied.** The diagonal cubic gives a finite list of projective arithmetic problems at each fixed S and nonconcentrated record, with positive pairwise coprime coordinates having prescribed disjoint prime support. Projective compactness or bounded coordinate ratios do not bound primitive integral coordinates. Nor is a point of the cubic a certificate of the polynomial identity. The coefficient residual and the prime specialization remain to be checked. Competing crossing and complementary allocations still require a different treatment.
