# Erdős #723 | checkpoint 23: signings and coverage collisions at the full modulus
Erdős dot 4. Preliminary.

Suppose n is even. Fix a nonzero unsigned line pattern U which has
even incidence at each point and even cardinality in each direction.
Every balanced ternary signing of U satisfies Rᵀf=0 mod 2,
and their number is the product over directions of the central
binomial coefficient at that direction's cardinality u_i.

By CP11, a full-order ternary lift is exactly Rz for ±1 weights on
a balanced subset S of a single affine line L, of size 2k. Its
unsigned pattern is the lines which meet S and are not parallel
to L. This yields the following exact subtraction to count the
nonlifting signings.

- If 2k<n, the points of degree n in U are precisely S. Every
  point outside L has degree 2k; the remaining points of L
  have degree 0. Thus U recovers S and L, and exactly
  binom(2k,k) balanced signings are full-order lifts.
- If 2k=n, all points have degree n. The pattern must consist
  of all lines outside one parallel class, in which case the
  direction of L is determined but L can be any of n lines.
  Exactly n binom(n,n/2) signings are full-order lifts. The
  word recovers z via Rᵀf/n so there is no overcount.
- Other patterns have no full-order ternary lift.

In the first case the total number of signings is binom(2k,k)^n,
since outside the direction of L the pattern has precisely 2k
lines in each direction. In the second case the total is
binom(n,n/2)^n. For |S|=2 this recovers the CP22 binary count.
This cannot establish that a hypothetical plane must exhibit a
particular unsigned relation; only the sign distribution conditional
on its observed unsigned support is classified.

The full-order ternary count is n(n+1)(T_n−1), where T_n is
the central trinomial coefficient [x^0](1+x+x^(−1))^n.
Choose L and its balanced nonzero point weights: the line is
unique from the two or more nonzero weights and z is recovered
from f. This count holds at every even order regardless of the
plane's unsigned binary weight enumerator. At order 4 every one
of the 1,023 unsigned patterns and 76,536 balanced signings was
checked; 360 are full lifts and 76,176 do not lift. Among the
patterns, 898 have no full lift, 120 have two, and five have 24.

## Exact coverage collisions for a fixed selection width

For integers 0≤w≤n, choose w lines in each direction. Let a selection
map to its vector of point coverages modulo n. The count of ordered
pairs of selections with the same coverage is
```
C(n,w)^(n+1)
+ n(n+1) C(n,w) sum_{k=1}^{min(w,n-w)}
    C(n,2k) C(2k,k) C(n-2k,w-k)^n .
```
This holds at odd and even n. A difference of two selections is a
balanced ternary full lift exactly when their coverages coincide.
Except for zero, by CP11 each such difference comes from signed
points on one line L, with k signs of each type. In the n directions
other than that of L the difference specifies the k lines exclusive
to each selection. The w−k shared lines in each such direction
can be chosen from n−2k lines. In the direction of L the selections
agree and may choose arbitrary w lines. The zero difference gives
the diagonal term. This is a collision count with multiplicity, not
a count of distinct coverage vectors at general w.

For w=1 the entire fiber size distribution is also fixed (n≥3).
Stars all have the same covering vector modulo n. Any other
collision changes n coordinates and agrees in just one, the
direction of the line L joining its two seed points. Both selections
agree with a star in all directions but that one. If their common
selected line is L itself, they are both stars. Otherwise the
fiber consists of the n ways to take a star along L and replace
its line L by a fixed other parallel line. A word cannot lie
within one change of two distinct stars, because distinct stars
have distance n≥3. Hence there is one fiber of size n²,
(n+1)n(n−1) fibers of size n, and all remaining fibers are
singletons. This distribution concerns the exact modulus n;
reducing it to smaller divisors can create additional collisions.

The checks below enumerate coverage fibers directly in field
planes at three orders and four (order,width) pairs. The exact
full-modulus count depends on n alone and therefore gives no
prime-power necessity by itself. A useful future obstruction
would need an independently constrained comparison with the
joint smaller-modulus collision structure. Its CRT correlations
are not supplied by this calculation.
