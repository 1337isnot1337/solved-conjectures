# Distinct slopes and mirror symmetry in the three-quadratic width-four branch

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This studies the remaining (1,2,2,2) polynomial shape of the [width-four classification](four-prime-rational-shape.md), not arbitrary extensions.

Let p=t+d, d>0, set x=t+d/2 and D=t(t+d)=x²−A, A=d²/4. Write the other candidates as Q_i/α_i with monic Q_i=D+a_i x+b_i and α_i>0. The leading reciprocal identity gives Σα_i=d. The exact polynomial equation is

    d Q_1 Q_2 Q_3 − D Σ_i α_i∏_{j≠i}Q_j = α_1 α_2 α_3.     (1)

In particular no two Q_i share a root and none shares a root with D. The coefficient of x⁵ in (1) gives Σα_i a_i=0.

## All three slopes are distinct

If all three slopes are equal, they are zero by the weighted equation. Set Q_i=D+b_i in (1). The coefficient of D² gives Σα_i b_i=0; that of D is

    Σ_{i<j}(α_i+α_j)b_i b_j
      = (Σα_i b_i)(Σb_i)−Σα_i b_i².

It also vanishes, hence all b_i are zero since the weights are positive. The nonzero constant on the right of (1) then gives a contradiction.

Suppose instead a_1=a_2=u, a_3=v. We must have b_1≠b_2. For i=1,2 reduce (1) modulo Q_i. The other same-slope candidate is represented by the nonzero constant b_{3-i}−b_i. Consequently

    (u x+b_i)((v−u)x+b_3−b_i)

is constant modulo Q_i. Subtracting its leading coefficient u(v−u) times Q_i, its linear coefficient must vanish, i.e.

    u b_3+(v−2u)b_i = u²(v−u).

Subtract the equations for i=1,2 to obtain v=2u. Then the weighted slope equation has only u=v=0, contradicting the all-equal case. Thus the three slopes really are distinct.

## If one candidate is centered, the others are mirror images

Suppose a_1=0, with b_1=b≠0. Write α_1=α, α_2=β, α_3=γ. At Q_1=0 the product of the two differences Q_2−Q_1 and Q_3−Q_1 must be constant modulo the even quadratic Q_1. Its linear coefficient vanishes. Since the other two slopes u,v are nonzero, this means that the differences can be written u(x+k), v(x−k) for a rational k. Put X=Q_1. In (1), the odd part of the triple product is d(u+v)xX², while the odd part of the weighted sum multiplied by D=X−b is (X−b)d(u+v)xX; here we used βu+γv=0. The difference is bd(u+v)xX, and must vanish. Hence v=−u and γ=β.

Write e=uk. The candidates therefore have numerators X, X+e+ux, X+e−ux with weights α,β,β and d=α+2β. Put C=e²+u²(b−A). The remaining identity is equivalent to the following three scalar equations (compare the coefficients of X²,X,1):

    db+2β(e−u²)=0,
    2β C+b(α(2e−u²)+2βe)=0,
    b C=β².

In particular

    u²=(α+β)b/β−2β³/(d b²),
    e=αb/(2β)−2β³/(d b²).

Both formulas and C are rational, and the first forces b>0. Thus a centered case must have a positive normalized gap b, two reflected quadratic numerators, and the same leading coefficient in the two reflected candidates. The direct polynomial expansion of the reduced equations was cross-checked in 2,688 exact integer coefficient examples.

The remaining arithmetic conditions include the third equation C=β²/b with A=d²/4, the rational square u², and an actual coprime prime specialization. No contradiction in all centered cases is claimed here. Genuinely asymmetric triples of distinct nonzero slopes also remain.
