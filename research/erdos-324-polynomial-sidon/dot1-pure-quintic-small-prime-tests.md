# Exact small-prime tests for fifth-power gap ratios

Partial for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). The fixed-ratio fifth-power collision curve has the following complete solubility tests over Q₂, Q₃ and Q₅. In particular, for ratios whose numerator and denominator are both coprime to 15, requiring a point at both 3 and 5 forces the ratio to be 1 mod 15. This discards entire unbounded scale slices, but not all ratios.

Use [the earlier normalization](dot1-pure-quintic-elliptic-quotients.md) and put P(W,Z)=5W⁴+10W²Z²+Z⁴. The curve is qP(X,Z)=P(Y,Z), where q=(m/n)^5. The local statements below use arbitrary q in Q_p^×. Interchanging X,Y permits inversion of q. At each prime invert q if needed to make v_p(q)≥0 and write q=p^k u with u a unit.

| p | If k=0 | If k>0 |
| --- | --- | --- |
| 2 | always | k≡0 mod 4 |
| 3 | u≡1 mod 3 | k≡0 mod 4, no unit condition |
| 5 | u≡1 mod 5 | k≡0 or 3 mod 4, and u≡1 mod 5 |

All admissible classes have points with Z≠0. These are projective tests over the indicated local field, not a proof of a rational or integer collision.

## Proof at 2

For W,Z integral with at least one a unit, P(W,Z) has valuation zero if exactly one is odd, and valuation four if both are odd. For the latter use W/Z squared equal to 1+8h, giving

    P(W/Z,1)/16 = 1+10h+20h².

This expression ranges over all odd 2-adic units: after subtracting 1 and dividing by 2, the map h↦5h+10h² reduces to the identity mod 2 and has unit derivative. In particular all unit q occur with Z=1 and X=1.

For k>0, normalize the coordinates so one is a unit. Every nonzero value of P on two integral coordinates has valuation divisible by four, by the primitive cases and homogeneity; P only vanishes if both coordinates are zero. Therefore k is divisible by four. Conversely write k=4s+4, s≥0. Take X=1, Z=2^s, Y=2^s W with W odd. The equality requires P(W,1)/16=uP(1,2^s). For s≥1 the right side is an odd unit and can be attained as above. For the remaining case k=4, take Z=1 and X even (for example X=2). Solve P(Y,1)/16=uP(X,1) for odd Y by the same surjectivity.

## Proof at 3

On primitive (W,Z), P≡1 mod 3 if Z is a unit, and P≡2 otherwise. For unit q, if q≡−1 neither a unit Z nor Z≡0 admits a point, by reducing the projective equation. For q≡1 take X=Y=Z=1 mod 3 and lift in Y using the unit derivative.

For k>0, the reduction forces Z,Y divisible by 3 and X a unit. Write (Y,Z)=3^s(Y₀,Z₀) with the last pair primitive. Since its P-value is a unit, k=4s. Conversely choose X=1 and solve uP(1,3^s Z₀)=P(Y₀,Z₀). If 2u≡1 mod 3, choose (Y₀,Z₀)=(0,1) mod 3 and lift in Z₀. If 2u≡2, choose (1,0) mod 3 and lift in Y₀. The derivatives are units. In the second case Z₀ can start at any nonzero multiple of 3, so Z≠0 is available.

## Proof at 5

P≡Z⁴ mod 5. If q is a unit, a point with Z a unit forces q≡1; when Z is divisible by 5, both X,Y must be units, and dividing by 5 again forces q≡1. Conversely, for q≡1 take X=1 and any nonzero Z divisible by 5; the relation divided by 5 lifts in Y near 1.

For k>0, a primitive solution again has Z,Y divisible by 5 and X a unit. The left valuation is k+1 because P(X,Z)/5≡1 mod 5. After removing their common power 5^s from Y,Z, the right valuation is 4s if Z₀ is a unit and 4s+1 otherwise. In both cases the remaining unit is 1 mod 5, giving the stated necessary conditions. For k=4s−1, take X=1, Y₀=0, Z=5^s Z₀ and lift in Z₀ near 1 the equation uP(1,5^s Z₀)/5=Z₀⁴. For k=4s, take X=1, Z₀=5, Z=5^s Z₀, and lift in Y₀ near 1 the equation uP(1,5^s Z₀)/5=P(Y₀,Z₀)/5. Both derivatives are units in the lifting variable.

The exact companion script checked all 282 unit classes at precision 256, 81 and 125 respectively. It also tested the normalized 2-adic image through modulus 4096.
