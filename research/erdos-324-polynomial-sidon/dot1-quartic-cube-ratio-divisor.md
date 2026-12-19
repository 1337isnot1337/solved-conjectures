# Fixed-ratio quartic divisor reduction with variable scale

Partial for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). This gives an exact divisor search for collisions of $f(x)=x^4+2x$ at a fixed cube ratio and fixed transverse displacement, with no bound imposed on the common width scale. It improves the preceding midpoint bound in this slice. The conjecture and the unrestricted quartic candidate remain open.

Fix coprime positive integers u>v. Write the two adjacent gaps as g=B u³ and h=B v³ for a positive integer B. Let X,Y denote their doubled midpoints in increasing order and set U=uX, V=vY and z=V−U. The [preceding bound](dot1-effective-perfect-power-gap-ratios.md) gives z>0. In these variables the collision equation is

```math
V^3-U^3+B^2(v^8V-u^8U)=C,\qquad C=4(u^3-v^3).
```

Put D=u⁸−v⁸, Q=u¹⁶+u⁸v⁸+v¹⁶, T=DU−v⁸z and N=z(3U²+3zU+z²)−C. The equation is B²T=N. Since X≥g, U≥u⁴, and z≥1, one has N≥3u⁸−4(u³−v³)>0. Thus T>0. Reducing D²N modulo T gives

```math
T\mid R(z),\qquad R(z)=Qz^3-CD^2.
```

For verification the exact subtraction is D²N−R(z)=3zT(DU+v⁸z+Dz). The algebraic identity and coefficient conversions were checked on 15,087 exact constructed quartic tuples with nonnegative rational linear coefficients.

## The divisor target never vanishes

The integer E=u⁸−u⁴v⁴+v⁸ exceeds 1 and divides Q, by difference of squares. It is coprime to 6: each of the two residue checks follows from coprimeness of u and v. Any prime l dividing E does not divide uv. For t=u/v in the residue field, t⁸−t⁴+1=0 gives t¹²=−1 by multiplying by t⁴+1. Also t⁴≠−1, since otherwise the first equation would give 3=0. Hence t has order 24. It follows that l divides neither D nor u³−v³, so gcd(E,CD)=1. If R(z)=0 then l would divide CD², a contradiction. This argument also extends to any fixed positive rational λ in place of 2 whenever E has a prime factor not dividing the numerator of λ.

## Exact reconstruction and improved scale exponent

For a fixed u,v,z, enumerate positive divisors of |R(z)|. Each gives U=(T+v⁸z)/D and V=U+z. Retain only integral X=U/u, Y=V/v and positive integral B with B²=N/T. Check midpoint parity, nonnegative reconstructed inputs, and the order x+g<y; all these conditions are necessary and sufficient by the same exact equation. No bounded search on B or on the midpoints is needed for a fixed triple u,v,z.

At fixed ratio, T≤|R(z)|≤(Q+CD²)z³ and hence X≤K z³ for a constant K depending only on u,v. The previous midpoint bound gives z≤K' B²/X for another such constant. Combining gives X⁴≤K(K')³B⁶ and therefore **X=O(B^(3/2))**, improving O(B²). This constrains isolated integer collisions as well as parameterized families. Neither estimate bounds B or z globally.
