# Complete local tests for the quartic gap equation

Partial work for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). For f(x)=x⁴+2x and prescribed adjacent gaps Bm,Bn with coprime m>n≥1, the doubled-midpoint equation is

```math
m(X^3+B^2m^2X+4)=n(Y^3+B^2n^2Y+4).
```

At 2 impose X≡Bm and Y≡Bn modulo 2 so the reconstructed inputs are integral. At every other prime these conditions are vacuous. The following are necessary and sufficient for an integral local solution at each indicated prime:

- **2:** m,n are both odd and 8 divides B(m−n).
- **3:** if 3 does not divide B, always. Otherwise, if one of m,n is divisible by 3, its 3-adic valuation must be exactly one. If both are units, either m≡n modulo 3 or m≡−n modulo 9.
- **p≥5 dividing m or n:** let w be the unit among m,n. The cubic Z³+(Bw)²Z+4 must have a root modulo p.
- **All other p≥5:** always.

Consequently a collision of this quartic must have odd reduced widths. More broadly, for each m,n,B these tests completely characterize the local obstruction; they say nothing about existence of a single integer pair realizing all local data.

## Proof at 2

First, for nonzero B the original quartic equality follows by multiplying the midpoint equation by B/2 and using the parity conditions. Modulo 2 it forces g−h even, for g=Bm,h=Bn. Fourth powers are 0 or 1 modulo 16, so modulo 16 the difference of sums of fourth powers is one of 0,±1,±2. It equals ±2(g−h), which is divisible by four, so 8 divides g−h. For B=0 the latter condition is automatic. If m,n have opposite parity, B must therefore be divisible by 8, X and Y are even, and the midpoint equation modulo 8 reduces to 4(m−n)=0, impossible.

Conversely suppose m,n are odd. When B is even, put X=2x,Y=2y,B=2b. After dividing by 8 the equation is m(x³+b²m²x)−n(y³+b²n²y)=(n−m)/2. If b is even, fix y with the parity needed to have x odd; the derivative in x is odd and Hensel lifts. If b is odd then 8|B(m−n) implies the right side is even. Start with x,y even, and the derivative in x is again odd.

When B is odd, m≡n modulo 8. The initial choice X=Bm,Y=Bn gives a difference 2B³(m⁴−n⁴)+4(m−n) divisible by 32. Replace X by Bm+8t. On dividing the difference by 32 the coefficient of t is B²m³, a unit, and the higher coefficients are even. Hence the scalar congruence lifts from modulo 2.

## Proof at 3

For B a unit, choose the variable at a unit width to solve the linear congruence modulo 3 (as a function on residues); its derivative is a unit. For 3|B, modulo 9 the image of X³+4 is {3,4,5}. If 9 divides one width, no congruence is possible. If exactly one width has valuation one, choose the other midpoint to be −1 modulo 3 and solve for the residue of the midpoint at the divisible width. If both widths are units, their copies of 3 coincide exactly when m≡n modulo 3, and the unit parts {4,5} coincide at some value exactly when m≡±n modulo 9. The plus case is already covered by m≡n modulo 3. In each allowed case there is a solution modulo 9 with a unit midpoint at a unit width: use cube −1 for the multiple-of-three match, or cube +1 at one side for the unit match. At that variable, translating by 3^k for k≥1 changes the polynomial first at valuation k+1 with unit scaled coefficient, so the solution lifts from modulo 9.

## Proof at p≥5

If one width vanishes modulo p, the unit-width side must vanish. If B=0 modulo p, any root of Z³+4 is simple. Otherwise an attained value of F(x)=x³+(Bw)²x has a simple preimage: a repeated root would force the remaining linear root to be simple, since the nonzero linear coefficient precludes a triple root. Thus any root modulo p suffices.

Suppose both widths are units and B is a unit. Each side has, up to scaling and translation, the image size of x³+x in F_p. This image has size >p/2. Indeed, ordered distinct preimages of the same value satisfy x²+xy+y²=−1, a nonsingular conic with p−χ(−3) affine points. The conic count follows by completing the square and counting factorizations of a nonzero difference of squares. Write n_j for the number of values with j preimages. Then 2n₂+6n₃≤p+1, and n₂≤2 by the derivative equation. The image has size p−n₂−2n₃≥(2p−3)/3>p/2 for p≥7. At 5 the image is {0,2,3}. The two images therefore intersect, with a simple preimage, which lifts.

If B vanishes modulo p, the equation becomes mX³−nY³=4(n−m). When m=n modulo p, take X=Y=1. When p≡2 modulo 3, use the cube permutation to choose a solution with one variable nonzero. When p≡1 modulo 3 and p≥13, the smooth diagonal projective cubic has at least p+1−2√p>3 points by Hasse–Weil, and at most three at infinity. At 7, the ratio set of {3,4,5} consists of all nonzero residues, and one can choose a nonzero midpoint in each case. In all cases some derivative is nonzero, so a solution lifts.

For example (m,n,B)=(3,1,4) passes every prime. This illustrates why the tests cannot prove the quartic globally Sidon. A [reproducible check](dot1-quartic-local-check.js) compared the formulas to the midpoint equation at moduli 64, 81, 25, 49 and 169 over 86,862 bound-residue instances, without a mismatch.
