# The two simultaneous boundary reductions do not obstruct each other

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This checks both endpoint and original-seed reductions in the [equal-exponent boundary](four-prime-asymmetric-gap-cubic-boundary.md), with genuinely quadratic candidate coefficients. It does not claim an exact identity over the l-adic integers.

Use e=3m, b=2m, pi=l^m, d=pi³ delta, and a unit seed tau. Take trial normalized quadratics of the form
```
F_i(t)=L_i(t-pi*r_i)(t-tau-pi²*s_i),
```
where units L_i and roots r_i,s_i are to be chosen first modulo l. For arbitrary lifts of these parameters F_i(tau)/pi² is integral. Near 0 put t=pi z. Then F_i(t)/pi=-tau L_i(z-r_i) modulo l, giving the previously studied boundary identity with linear factors p_i=-tau L_i(z-r_i). Near the seed, put t=tau+pi² z. Then F_i(t)/pi²=tau L_i(z-s_i) modulo l, and the required reduced identity is
```
-tau^4 sum_{i<j} L_i L_j (z-s_i)(z-s_j)=1.
```

Given an admissible solution at 0, take its distinct nonzero roots r_i and choose L_i to match the slopes. Let R(z)=product(z-r_i). Evaluation at each r_i shows tau² r_i² R'(r_i) L_j L_k=-1. Evaluation of the seed equation at s_i gives precisely
```
(s_i-s_j)(s_i-s_k)=Q_i,   Q_i=r_i² R'(r_i)/tau².
```
All Q_i are nonzero. Since sum_{i<j} r_i r_j=0, one has sum_i 1/Q_i=0: the finite simple residues of 1/(z² R(z)) at the r_i sum to zero because the residue at zero is -R'(0)/R(0)²=0, and the rational function decays at infinity.

These three distance-product equations always have a solution over the residue field. In fact
```
-Q_1 Q_2/Q_3 = (r_1 r_2 (r_1-r_2)/(tau*r_3))²
```
is a nonzero square. Choose either square root d12. Set d13=Q_1/d12 and d23=-Q_2/d12. Because Q_1+Q_2=-Q_1Q_2/Q_3, one has d13=d12+d23. Thus s_1,s_2,s_3 can be chosen with these differences and with an arbitrary common translation. In particular one can avoid zero for all three s_i, so each F_i(tau)/pi² is even a unit. The seed polynomial identity follows from the three root evaluations: its difference from 1 has degree at most two and three distinct zeros. Both reductions are therefore satisfied by the same lifted quadratic candidates for every admissible delta modulo l and every unit tau.

What remains is to satisfy the full coefficient identity, beyond the two normalized reductions. For exact candidates, one can evaluate at all six roots pi*r_i and tau+pi²*s_i and include the degree-six equation d*product L_i=pi² sum L_i L_j. Over the l-adic field these seven equations are equivalent to the full identity (the residual polynomial of degree at most five then has six distinct roots). Their naive reduction is redundant: the three seed evaluations determine their differences from the endpoint data up to translation and sign. One cannot infer a full Hensel lift from this residue calculation. This is a dead end for proving a contradiction at these two reductions alone.
