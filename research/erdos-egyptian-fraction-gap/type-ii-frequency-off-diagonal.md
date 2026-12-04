# Averaging the unequal-frequency Type II determinant term

Partial work for Erdős #287, issue #238. Complements the [equal-frequency count](type-ii-frequency-diagonal.md) at the nonzero-determinant coefficient norm of [Peng, §5.3, p. 19](https://hexagonmath.org/pdf/2612.00039v1#page=19). It does not establish the spectral estimate or a new starting cutoff.

## Statement

Use the variables of the equal-frequency note: q1,q2 in [Q,2Q), 0<|t|<=K, short variables n,n' in [V,2V), frequencies 0<|h|,|h'|<=H, and J=Δ q1 q2. Strip fixed positive factors ℓ, Δ; a is a fixed nonzero integer. Restrict h=h' mod J; other record constraints can be discarded in this upper bound. After separating (q1,n,n',t) for each indexed coefficient by Cauchy, expand its frequency norm. Take the terms from *different* ordered frequency pairs with the same nonzero determinant D=hn'-h'n. With short coefficients bounded by a fixed divisor power times a fixed log power, the absolute contribution is
```
 O( L tau(|a|)^B tau(Δ)^B K V H^3 ), provided H>=Q^2.
```
Here L is a fixed power of 1+log X when all variables and determinant arguments are <=X in absolute value; B and the implied constant do not grow with k. This recovers the unequal-frequency length monomial in Peng's coefficient norm. It does not include the outer labels or the outer fiber over n1|c.

## Pass the fiber weight to the first frequency pair

The group bound is 2 tau_3(q1 n n') tau(|atD|). Its factors separate by tau_3(q1 n n')<=tau(q1)^2 tau(n)^2 tau(n')^2 and tau(|atD|)<=tau(|a|)tau(|t|)tau(|D|). The number of other frequency pairs for the same n,n',D is at most 4H gcd(n,n')/V. Indeed, with n=g u and n'=g v, gcd(u,v)=1, all pairs differ by integer multiples of (u,v); bound the number of nonzero steps by the frequency lengths. The second frequency pair need not satisfy any additional condition for this upper bound.

Keep h'=h+Je in the *first* pair. There are O(1+H/J) possible e, and
```
 D = g [h(v-u)-Jeu].
```
For each fixed e and g, set U=V/g (so U>=1/2). The sum of the fixed divisor weights over u,v in [U,2U), |h|<=H, with bracket nonzero, is O(U^2 H L) times a fixed power of tau(g). For this bound:

- If U>=H, fix h,u and average in v. The slope is h, nonzero. Divide out the content, at cost at most a fixed power of tau(|h|). The bracket has size O(UH), because |Je|<=2H. The averaging length U is at least a fixed positive power of this local bound. Use primitive-progression packing as in the preceding note, and Hölder for the weight on v. Then use ordinary divisor means on h and u.
- If H>=U and v differs from u, average in h. The slope is v-u, and its divisor power averages over u,v: each nonzero difference has O(U) representations, so ordinary divisor means and Hölder bound all the u,v weights by O(U^2 L).
- If u=v, primitivity forces u=v=1. The bracket is nonzero only for e nonzero, when its magnitude is |Je|. Sum its divisor weight over e by submultiplicativity and the ordinary mean over |e|<=2H/J. This diagonal in the *short variables* costs O(H(1+H/J)L tau(J)^B) at the unique possible g range V<=g<2V, before summing over g and including its weights. Here U is between 1/2 and 1, so the same estimate summed in e holds with U^2 included and with a separate factor tau(J)^B. The case e=0 contributes nothing to this diagonal.

For the first two cases, use actual g to split the weights, then drop primitivity when bounding the sum. Including the gcd factor for the count of other frequency pairs gives a sum proportional to
```
 (H/V) sum_{g<2V} g tau(g)^B (V/g)^2 H(1+H/J)
   << L V H^2 (1+H/J).
```
The third case obeys the same bound with the additional tau(J)^B. The latter factor separates over Δ,q1,q2. The t sum of a fixed divisor weight is O(K) times a log power. The two q sums cost O(Q^2) times log powers, and Q^2(1+H/J)<=Q^2+H<=2H. No long interval for the frequency jump is assumed.

## Exact consistency check and remaining work

Across 616 integer families (V=2..12, H=2,4,...,16 and J=1..7), I checked 5,445,940 retained records with both frequency signs, of which 578,732 had n=n'. Every reduced determinant identity held. The exact count of other equal-determinant frequency pairs satisfied the stated gcd line bound in all tested fibers, covering 11,239,964 ordered unequal-pair instances.

The two new Type II notes remove the pointwise maximum for the product-and-determinant multiplicities in the coefficient norm. They do not remove the separate level/fiber bounds in the spectral argument, control the signed remainder end to end, or cover the unenumerated finite interval.
