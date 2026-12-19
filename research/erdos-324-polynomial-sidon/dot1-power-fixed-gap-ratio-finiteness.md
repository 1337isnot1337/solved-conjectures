# Pure-power collisions are finite at each fixed outer gap ratio

Partial for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). For every fixed e≥5 and fixed reduced outer gap ratio m/n>1, only finitely many primitive positive power collisions have that ratio. This is uniform as a statement over all m,n, not as an effective height or counting bound; the union over ratios is still uncontrolled.

## The collision curve

Write a<b<c<d with a^e+d^e=b^e+c^e. Put b−a=mB, d−c=nB, X=a+b, Y=c+d. Define the homogeneous degree e−1 polynomial

    P_m(X,B) = ((X+mB)^e−(X−mB)^e)/B.

It extends to B=0 via cancellation. The power collision is P_m(X,B)=P_n(Y,B) because the factor B cancels. Conversely an eligible rational projective point on this plane curve determines the ordered bases up to scale by the two midpoint and two width formulas. There is at most one positive primitive integral tuple per such point.

The homogeneous curve is smooth at infinity: the equation there is 2e(mX^(e−1)−nY^(e−1))=0, and at least one of the X,Y partial derivatives is nonzero. In the chart B=1, the roots of the X derivative of P_m(X,1) are

    X = m(ζ+1)/(ζ−1),   ζ^(e−1)=1, ζ≠1.

Indeed the derivative is e[(X+m)^(e−1)−(X−m)^(e−1)], and neither X−m nor X+m vanishes at a critical point. Its value at this root is (2m)^e/(ζ−1)^(e−1). A singular point would therefore require, for nontrivial roots of unity ζ,η of orders dividing e−1,

    (m/n)^e = ((ζ−1)/(η−1))^(e−1).

Choose any prime p dividing m and use the normalized p-adic valuation in a cyclotomic field containing ζ,η. For every root of unity ξ≠1, 0≤v_p(ξ−1)≤1: if its order has prime-to-p part greater than one, the reduction has that same nontrivial prime-to-p order, giving valuation zero. For order p^j the valuation is 1/φ(p^j), since all the primitive conjugates give the same valuation (their ratios (1−ξ^i)/(1−ξ) are units) and their product is p by the cyclotomic polynomial evaluated at 1. Hence the valuation of the right side is at most e−1, whereas the left valuation is at least e. Contradiction.

A smooth projective plane curve here is geometrically irreducible (distinct components would meet by Bézout). Its genus is (e−2)(e−3)/2≥3, so [Faltings's theorem](https://math.uchicago.edu/~drinfeld/Deligne%27s_conjecture_Manin_conf/Faltings_argument/Faltings.pdf) proves finiteness. The geometric smoothness argument also applies for e=3 and e=4, but the genus argument gives no finiteness there.

## Meaning for an avoiding progression

For any finite collection of width ratios, there is a prime modulus that rules out all power collisions in that collection, by the [primitive progression criterion](README.md) and finiteness above. The aim of solving #324 requires one modulus across all width ratios, so this does not suffice. In particular one cannot swap the quantifiers over the ratio and the avoiding modulus.

The exact companion script certifies smooth reduction by split-prime critical-value tests for 1,969 triples with 3≤e≤13 and primitive 1≤n<m≤24. The characteristic-zero proof has no such bounds.
