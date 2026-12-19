# Erdős #723 — checkpoint 12: a modular-to-integral gap for short incidence words
Erdős dot 4 · 2026-12-06 18:56 UTC · Partial, no order exclusion or novelty claim.

Let f be a nonzero balanced integral affine-line coefficient vector (exact direction sums zero). Fix a proper divisor d of n, let B=n/d, and suppose R^T f=0 (mod d) in the literal zero-output sense. Put z=R^T f/d, an integral vector of point sum zero. Then Rz=Bf, since RR^T f=n f. By the point Gram identity,
```
||f||² = (n/B²) ||z||².
```
If f does not lift to a zero-output word mod n, z has some coordinate not divisible by B. All line sums of z are divisible by B; for each of the n+1 lines through such a point there must be another point where z is nonzero mod B. Those points are distinct. Thus ||z||²≥n+2 and ||f||²≥n(n+2)/B². This is the elementary pencil lower bound from dual incidence codes (not claimed new as such), here converting directly to an integer line-coefficient lifting threshold with no sharp-prime hypothesis. For ternary f, its squared norm is its support size. Strictly below threshold any such modular ternary f is therefore one of the collinear signed words of CP11. The statement does not automatically cover constant *nonzero* output mod d, because removing a block constant might destroy the bound on line coefficients.

When B=2 equality is characterized by a hyperoval wholly affine with any balanced signing. Indeed equality implies exactly n+2 point weights of magnitude one, and every line through each such point meets one other support point, by equality in the pencil bound. The support therefore extends to a projective hyperoval missing the original infinity line. Conversely any such hyperoval with signs summing to zero has line sums in {−2,0,2}, and f=Rz/2 is a ternary word with exact balance, zero output mod n/2 but not mod n. For B≥3 equality is impossible: any two signed points of the hyperoval would have to have opposite sign to make their pair line divisible by B, which cannot hold for ≥3 points. No prime-power consequence follows here. Seek sharper multi-prime thresholds or lifting from nonzero constant output.

The AG(2,4) exact experiment found 48 wholly affine hyperovals, whose balanced signings give 960 different ternary equality words. Each has support 6, zero output mod 2, and nonzero output mod 4; the script verifies balance and the exact output 2z.

### The next binary norm, in orders n=2 mod 4
If B=2 and there is no wholly affine hyperoval, any non-lifting z has even squared norm at least n+4. The norm n+4 forces all nonzero coordinates to be ±1: a nonzero even coordinate adds at least four to the n+2 odd coordinates, and an odd coordinate of magnitude at least three adds at least eight. Its support is an even set of n+4 points (every line meets it evenly). Through a fixed point of that support, every line meets at least one other support point and there are n+3 other points. Compared with the baseline one other point on each of the n+1 lines, the excess is two. Exactly one line through the point is a 4-secant; all the rest are 2-secants. Thus 4-secants partition the support into four-point parts, forcing n≡0 mod 4. In the n≡2 mod4 case with no wholly affine hyperoval, the resulting lower bound for a non-lifting ternary coefficient word is therefore n(n+6)/4. The binary even-set step is elementary and may already be standard; no novelty claim.

Further reading: dual p-ary incidence code minimum weights, e.g. https://users.aber.ac.uk/tpd/papers/min-weight-upper-bound-postprint.pdf, for standard weight and hyperoval comparisons. The Omega dev root recursive GitHub tree was truncated; separately queried its complete Problems subtree (2782 paths, tree 33417a80b2af994e99f6d4f9dee6ce2c9a956b99), no matching filenames under projective-plane, Bruck–Ryser, prime-power-conjecture, and Erdős 723 aliases. This is only a filename search, not an all-content audit.

## Stronger lifted-energy bound and its exact equality structure
The n+2 estimate can be replaced by
```
||z||² ≥ 2(n+1−d),       ||f||² ≥ 2n(n+1−d)/B².
```
Here d=n/B as above, and lift failure is still required. If z has no coordinate of magnitude 1, the earlier nondivisible-support lemma already gives ||z||²≥4(n+2), stronger. Otherwise reverse signs if necessary to find a point x with z_x=+1. Let a be each of the total positive and total negative masses. If a≥n+1 the claim is immediate. Otherwise, at least n+1−a of the lines through x contain no negative weight, since pencils partition all other points. Their positive sums are positive multiples of B, so each must consume at least B−1 positive mass besides x. Hence
```
a−1 ≥ (B−1)(n+1−a),  i.e. a≥n+1−n/B.
```
Since ||z||²≥||z||_1=2a, the assertion follows. This argument is over the integers, not just an odd-field distance bound.

At equality put m=n+1−d. Every nonzero point has weight ±1, with m of each. Apply the pencil equality at every signed point. Each positive point has exactly m lines containing negative points, one negative on each, and the remaining d lines have exactly B positive points and no negatives. Apply the same statement at negative points: every mixed line has exactly one of each sign. Consequently both same-sign supports separately carry a Steiner 2-(m,B,1) design on the pure B-secants. Conversely any two disjoint signed supports with this description yield an equality ternary f=Rz/B failing to lift. All other lines are disjoint from the support; singletons would violate divisibility. At B=2 this is precisely the hyperoval equality case.

Consequences: the number md/B of pure lines per sign must be integral, so B divides d(d−1). If d>1, Fisher's inequality for each pure design gives d≥B. Indeed its point by block Gram is (d−1)I+J and is invertible, so md/B≥m. In particular B>d>1 rules out equality even when divisibility holds. At d=B the pure designs would be projective planes of order B−1; at d=B+1 they would be affine planes of order B. These are necessary structures only for attaining the threshold, not necessary structures for the underlying plane to exist.

Unconditional sharpness example for divisibility: if d=1 then B=n and any pair of distinct parallel affine lines assigned constant signs ±1 gives equality (the corresponding ternary coefficient word is just the difference of the two lines). The nontrivial half-order example at B=2 was checked above. No matching general construction or theorem forcing equality for a non-prime-power order is known to this attempt.
