# Averaging the frequency-diagonal Type II determinant term

Partial work for Erdős #287. This is the term with both frequency differences zero in the fiber-energy argument of [Peng, §5.3, p. 19](https://hexagonmath.org/pdf/2612.00039v1#page=19). Each retained determinant itself is nonzero. This is not a bound for the rest of Type II or a new cutoff for the conjecture.

## Arithmetic reduction

Use q1,q2 in [Q,2Q), 0<|t|<=K, n,n' in [V,2V), and 0<|h|,|h'|<=H. Fix the positive stripped factors ℓ,Δ and put J=Δ q1 q2. The opened congruences n'=n mod |t|ℓJ and h'=h mod J give
```
 n' = n+tℓJ d,    h'=h+J e,    (hn'-h'n)/J = htℓd - en.
```
The sign of t is harmless. Write D=hn'-h'n. The frequency is w=atD, for fixed nonzero integer a. At fixed (q1 n n', q2, w), separate the records by (q1,n,n',t) using Cauchy. There are at most 2 tau_3(q1 n n') tau(|w|) groups, where tau_3 counts ordered triples. This follows by factoring the first argument into q1,n,n' and using |t| divides |w|. This is an upper bound, not an assertion that all the factorizations are compatible. Fixed nonzero rescalings of the indexed coordinates do not change the fibers.

Now expand the squared frequency sum within each group. Take just the part where the two ordered frequency pairs agree. Suppose each short coefficient is at most a fixed power of tau(n), times a fixed power of a logarithm. For this part Cauchy gives a weighted sum over individual retained records. By submultiplicativity, `tau_3(q1 n n')<=tau(q1)^2 tau(n)^2 tau(n')^2` and
```
 tau(|w|) <= tau(|atJ|) tau(|htℓd-en|).
```

## Bound the weighted sum

Assume all positive arguments of divisor functions before and after the reduction, including after extending d to the full interval |d|<=V/(|t|ℓJ), are at most X. Assume V/(|t|ℓJ) >= X^η for a fixed η>0, uniformly on the block. Powers of logarithms below are fixed in terms of η and the fixed short-coefficient orders.

For fixed q1,q2,t,n,h,e, average the weights on n' and htℓd-en over d. A linear progression Ad+B with A nonzero, after dividing by gcd(A,B), is primitive. The removed content costs at most tau(|A|) to the relevant power. For a primitive progression and d in an interval of length at least X^η, every divisor b of a nonzero value is coprime to its slope; it occupies at most one class modulo b. The small-factor packing argument of [the Type I note](type-i-mean-determinants.md) bounds every fixed moment of the divisor function by the length times a fixed power of 1+log X. The count works for absolute values of signed terms as well; just omit zero. Hölder in d treats both progressions simultaneously. The slopes here are tℓJ and htℓ, so the paid contents separate into fixed divisor powers on t, ℓ, J, h. In particular, a short frequency difference e=0 does not create an exceptional case: the second slope is nonzero since h is nonzero.

Sum over n and h by ordinary divisor means. There are O(1+H/J) choices of e. The resulting bound for each q1,q2,t is
```
 O( L tau(|a|)^B tau(ℓ)^B tau(Δ)^B tau(q1)^B tau(q2)^B tau(|t|)^B
     V H (1+H/J) V/(|t|ℓJ) ),
```
where L is a fixed power of 1+log X; the weighted q sums have size O(Q times a fixed log power); the t sum has reciprocal weight and costs just a log power. With J>=Q^2, the total is
```
 O( L' tau(|a|)^B tau(ℓ)^B tau(Δ)^B
       (V^2 H + Q^(-2) V^2 H^2) ).
```
This gives the first and third length monomials of the published norm count, without the maximum of a divisor function in this part. At the ideal Type II lengths V/K=S', the averaging interval is S'/(ℓ Δ Q^2), up to constants. For the 26-group row, s'>1/26 and 2θ<=1/800 give a positive power margin before stripping factors. The argument handles H near Q^2, where averaging over the frequency jump e may provide no long interval at all.

## Scope and exact checks

I enumerated 1,552,614 nonzero-determinant records in 144 integer families with V=2..13, H=2,4,...,12, ℓ=1,2, Δ=1, q1,q2=1..4 and t=1..3. Every reduced determinant identity held and all ordered factorization fibers tested were below the stated cap. There were 252,022 output buckets with more than one (q1,n,n',t) group. The computation tests the encoding and Cauchy grouping, not the asymptotic bound.

The other part of the frequency energy has nonzero frequency differences. Its gcd factor couples n to n'; the argument above does not allow dropping that factor or its congruence. Nor does this estimate cover the outer fiber over n1|c or the level divisor bound in the spectral completion.
