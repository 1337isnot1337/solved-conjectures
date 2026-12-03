# Erdős #287: primitive affine forms need divisibility only on graph edges

**Partial result, not a proof or a smaller end-to-end cutoff.** This separates the requirements of the arithmetic embedding in [Peng, Lemma 2.3](https://hexagonmath.org/pdf/2612.00039v1#page=4) from the intercept-one assumptions in his distribution theorem. It builds on [the smaller template](smaller-grouped-template.md).

## Graph-only construction

Take k ordered vertices in G equal groups and any set of allowed edges. There exist a scale S, a common slope parameter A, positive offsets a_i, and contents c_i=gcd(A,a_i) with these properties:

- The normalized differences (a_j−a_i)/S differ from the signed group differences by less than 10^−4.
- For a selected edge i<j with d=a_j−a_i, d divides A,c_i,c_j. No such condition is imposed on other edges.
- The forms T_i(n)=(A/c_i)n+a_i/c_i are primitive and simultaneously admissible: for each prime a residue n avoids all roots. They have distinct roots at primes not dividing A or any offset difference.
- log A and log max a_i are O(k^5/log k), and log max c_i is O(k^4/log k).

Use the small-prime classes and independent offset choices h_i in the earlier note, taking P≥k, log H0=O(k^3/log k), H0=max h_i. The same local lemma applies to the smaller collection of bad events formed by two disjoint **selected** edges. For a prime p>P in a selected difference, put E=max_edge v_p(h_j−h_i) and take an endpoint j0 of an edge realizing E. The residue u=−h_j0 mod p^E satisfies the edge congruences: each other p-edge meets the maximizing edge and has smaller or equal precision. Among the p lifts mod p^(E+1), at most k are forbidden by u+h_i≡0; choose any other lift. At small primes p≤P take u≡0 mod p^(E_p) as before, so v_p(u+h_i)<E_p and selected differences have valuations at most those of both endpoints. Let A be the product of these CRT moduli, take 0≤u<A, and set a_i=u+h_i.

The chosen valuations give v_p(a_i)<v_p(A) for every p|A, making every form a nonzero constant mod p. For p∤A each form has one root; p>P≥k leaves a class outside all roots. At such primes the root in n is −a_i/A, so distinctness fails only when p divides a difference. The exact translation condition at an arbitrary p and prescribed offsets (without the local lemma) is that the congruence at an endpoint of one maximum-valuation edge imply the congruence at an endpoint of every other p-edge.

For the size bound, write Q0 for the small-prime modulus. Then A≤Q0·prod_selected d², giving the claim for A and therefore max a_i≤A+H0. For each i, the large-prime part of c_i divides the product of the differences incident to i in the **complete** graph. Indeed let r=v_p(c_i)>0. We know a_i≡0 mod p^r and r≤E. If i differs from j0, then p^r divides h_i−h_j0; if i=j0 use the other endpoint of the maximizing edge. This argument uses at most one witness difference for each p, so the entire c_i divides Q0·prod_{j≠i}|h_i−h_j|. No claim about the analogous product only over selected edges is needed.

### Optional distinct slopes

The basic construction allows repeated slopes, though offset roots stay distinct away from the exceptional primes. To force the slopes distinct too, choose distinct primes r_i>max(H0,P), each in its own successive Bertrand interval, so log r_i=O(log(H0+P)+k). Add r_i² to the CRT modulus for A, and choose u≡−h_i+r_i mod r_i². Exactly c_i, among all the contents, now has r_i as a factor, and v_(r_i)(a_i)=1<2. This preserves simultaneous admissibility and adds only O(k(log(H0+P)+k)) to log A and O(log(H0+P)+k) to each log c_i. None of the displayed height orders change. The untagged construction is the one tested below.

## Arithmetic consequence and analytic gap

If T_i(n),T_j(n) are prime on a selected edge, then the integers
```
(A n+a_i)/d=(c_i/d)T_i(n),   (A n+a_j)/d=(c_j/d)T_j(n)
```
are consecutive. Use Peng's graph, scale N=SM/A and interval c_-N<n≤c_+N. The interval placement proceeds with max a_i/S as in Lemma 2.3, but the prime lower bound now uses C=max c_i: both primes are greater than c_-SM/C. Thus the cutoff for their possible cofactors anywhere up to M is at most K=max(1, ceil(C/(c_-S))). Using the same arithmetic exclusion bound, log log M sufficiently large of order log(C+2) handles cofactor exclusion and prime size. The offset placement only needs M≫max a_i/S, which is weaker at these scales. The sufficient arithmetic log-log scale goes from O(k^5/log k) in the previous construction to O(k^4/log k), conditional on finding the corresponding prime hits. These are bounds for constructions, not assertions that their actual heights attain those orders.

The sieve still needs *all* pairwise roots distinct away from its exceptional moduli, but not divisibility on all pairs. For the new forms T_i=A_i n+B_i, conditioning on p=T_j changes the split congruence labels to B_j−A_j B_l/A_l and roots of the factors A_i(p−B_j)+A_j B_i. [Peng's Theorem 5.1](https://hexagonmath.org/pdf/2612.00039v1#page=10) is stated for intercept one and a particular fixed base class. Coincidence of root counts outside the exceptional primes is not a proof of its finite uniform discrepancy bound for the new labels. In addition, nothing here shrinks its independent lower bound on the scale. The next analytic gate is to verify exactly which of the bilinear estimates survive arbitrary primitive intercepts before using this construction in any finite reduction.

## Exact exercise

The [BigInt checker](primitive-graph-template-check.js) accepted 24 templates in 40 attempts at k=4,6,8, verified 192 selected edge identities at three n-values, and verified 3,314 local no-root checks. It found 200 nonedges whose difference does not divide the lower content, so the tested relaxation is strict. These are construction tests, not a search for a counterexample to the conjecture.

## Exact root encoding and the remaining base-class obstruction

With optional tags, c_j>H0. For a fixed prime coordinate j define b_i=(a_j−a_i)/c_j, including b_j=0. All b_i are distinct rationals in (−1,1). Set s_i=L/(1−b_i), where L is any common multiple of the numerators of the reduced fractions 1−b_i. Then the s_i are distinct positive integers, s_j=L, and 1−s_j/s_i=b_i. Thus all split roots in the prime variable are already representable in the *exact syntactic form* of Peng's Theorem 5.1, not just in its root-count pattern. The new exceptional primes can be added to W, since their number and maximum size are controlled by the products of the slopes and differences. This encoding does not transfer the fixed base class: the prime p=T_j(n) lies in B_j mod A_j already before choosing a class in n modulo W. The theorem fixes 1 mod F.

There is a simultaneous obstruction to solving this by an input shift. If for every i there were a shift (even a separate shift for each i) making the new constant 1 modulo A_i, then B_i≡1 mod A_i, so a_i≡c_i mod A. Since the primitive construction gives c_i≤A/2, and H0<A/2 after the optional tags, for any pair both |c_j−c_i| and |a_j−a_i| are <A/2. The congruence forces a_j−a_i=c_j−c_i. On each selected edge, d then divides both c_i and c_j, and the small contents would themselves be offsets of an intercept-one construction on the graph. This proves why a cheap reparametrization cannot be assumed; it does not rule out finding such contents by a dedicated new construction. For the existing primitive construction it remains necessary to handle arbitrary unit base classes in the distribution result, or to find another sieve argument.

## Live source recheck, December 3

The [live entry](https://www.erdosproblems.com/287) and [actual discussion](https://www.erdosproblems.com/forum/thread/287) were recovered directly after earlier tool denials. The entry still shows no proof claims and lists `stffp` as currently working on the problem. The thread records the positive-denominator clarification, exact finite searches, good-prime chains, top-layer obstructions, and Pr Huang's August Ford–Maynard route with a generated Type-II estimate and replacement audit still missing. That older open analytic gate is distinct from the fixed-class question for Peng's December preprint. No complete solution was found and no reservation is made.
