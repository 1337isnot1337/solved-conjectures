# Effective bound in the square-leading displacement class

Partial result for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). For the test polynomial f(x)=x⁴+2x, fix a reduced cube gap ratio (u/v)³, u>v>0. In the collision family where the positive second displacement k satisfies 6Qk square, the doubled smaller midpoint obeys **X=O_{u,v}(B^{4/3})** with effective constants. This is one square class of displacements, not a bound for the other classes or a solution.

Use the notation and identities of [the previous checkpoint](dot1-quartic-second-displacement.md): U=uX, z=vY−uX>0, D=u⁸−v⁸, S=u⁸+v⁸, Q=u¹⁶+u⁸v⁸+v¹⁶, C=4(u³−v³), A=D²B²−3Sz², W≥0 the square root of the discriminant in U, and k=A−DW. Write M=48QC. If 6Qk is square, write k=Kh² with K the squarefree part of 6Q and h a positive integer. Put J=√(24QK), an integer, P=2J²z²+12SK²h², and L=4JDKhB. The exact displacement equation gives

    L² − P² = 48D²K²(k² − Mz).

Indeed 2D²k B²=12Qz⁴+6Skz²−12CD²z+k²; multiplying by 8J²K and subtracting P² cancels the z⁴ and z² terms. The constant simplifies by 4Q−3S²=D².

## Nonzero difference

For L≠P, the absolute difference is at least P, since L and P are positive integers, and P≥48QKz². Hence

    z² ≤ (D²K/Q)(k²+Mz).

In particular z≤max(2D²KM/Q, √(2D²K/Q) k), so z≪_{u,v}k.

## Zero difference is a bounded exceptional case

If L=P, then z=k²/M. The candidate roots of the original quadratic in U are

    U₋ = v⁸z/D + 8QC/(Dk),
    U₊ = v⁸z/D + 2Qz³/(Dk) − 2DC/k.

These follow from the quadratic formula with DW=A−k; for U₊ additionally substitute L=P for B. In either case an actual collision needs U integral, so U₋ requires k | 8QC and U₊ requires k | 2Qz³−2D²C. In the latter case multiply the divisibility by M³ and substitute Mz=k² to get k | 2D²CM³. Both possibilities are bounded effectively at fixed ratio; then z and B are bounded by the displayed equations and only finitely many U are possible. This extra integrality check is necessary: the zero-difference equation alone has unbounded positive integral (k,z,B) at a fixed ratio when h is a multiple of a suitable fixed denominator.

## Midpoint bound

The earlier estimates give X≪z³ and z≪B²/X with effective fixed-ratio constants. Bounded z is therefore harmless. If X is at most a sufficiently large fixed multiple of B, the claimed estimate already holds; otherwise the second inequality gives A≥D²B²/2. For large enough z the factorization k(A+DW)=12z(Qz³−CD²) then gives 0<k≪z⁴/B². In the nonzero-difference case z≪k gives z³≫B², so z≪B²/X yields X≪B^{4/3}. The remaining case was bounded above.

The accompanying exact-integer script checks 13,500 instances of the difference identity and 90 integral exceptional triples with neither root integral.
