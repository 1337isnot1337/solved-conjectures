# The complementary gap exponent is bounded at every fixed core

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This closes the last *fixed-core finiteness* gap for an excess M with a sole repeated prime, in the even-seed three-quadratic branch. It does not bound the squarefree core or settle #313.

Use the [complementary gap allocation](four-prime-asymmetric-gap-one-bad-lift.md). Set V=l^e and U=l^(a-3e), so
```
C=(V c_1,V U c_2,c_3),  E=(V U e_1,V e_2,e_3).
```
The squarefree stripped products equal S and c_3!=e_3 by the centered obstruction. The odd gap d divides c_3-e_3, so after fixing S and its allocations there are finitely many d,l,V. The two good denominators A_1,A_2 are then drawn from a finite list independent of U, and the bad denominator is H U with H fixed positive (the bad l-power is V³ U). Write h_i=dK_i. The derivative moments are
```
h_1/(V c_1)+h_2/(V U c_2)+h_3/c_3 = U e_1/c_1+e_2/(U c_2)+e_3/c_3-3,
h_1/(V U e_1)+h_2/(V e_2)+h_3/e_3 = c_1/(U e_1)+U c_2/e_2+c_3/e_3-3.
```

## One of the three integers stays bounded

For fixed data, positivity in the moments bounds all h_i by a computable constant times U, so the two cross terms with factor 1/U stay bounded. Choose eta>0 sufficiently small so that h_3<=eta U implies both h_1,h_2 exceed a fixed positive fraction of U once U is large enough. In that case the leading identity gives
```
K_3/(HU+K_3) = A_1/(A_1+K_1)+A_2/(A_2+K_2) <= C/U
```
for a fixed C. For U>2C this bounds K_3 by 2CH. If h_3>eta U, the same left side is bounded below by a positive constant. Then one term on the right is at least half that constant, bounding one of K_1,K_2. The cutoffs are effective using the displayed inequalities and their fixed rational coefficients. Thus, above a computable U threshold, at least one h_i belongs to a fixed finite list of positive integers.

## No fixed coordinate gives an identically satisfied leading equation

Fix a positive value of that coordinate and solve the two moments for the other two as rational functions of U. Any singular denominator only gives finitely many U; discard or check these separately. It suffices to show the leading reciprocal equation is not an identity of rational functions.

**Fixed h_3.** The determinant in h_1,h_2 has exactly two distinct nonzero potential poles, at U=±sqrt(c_1 e_2/(c_2 e_1)). At a pole either both h_1,h_2 blow up, or neither does, because the null direction at that U has both entries nonzero. If both blow up, their two leading fractions vanish and the remaining fraction cannot equal 1 since h_3>0. Thus an identity would make both poles removable. The functions are regular at 0, grow at most linearly at infinity, and must then be affine. Reading their constants at zero and slopes at infinity gives h_1=V(e_1 U+c_1), h_2=V(c_2 U+e_2). Substitution yields h_3=e_3-5c_3=c_3-5e_3, contradicting c_3!=e_3.

**Fixed h_1=k>0.** The case of fixed h_2 follows by reflecting the endpoints and swapping good indices. The only finite nonzero potential pole of h_2,h_3 is at U=c_3 e_2/(e_3 c_2). If both functions blow up there, the leading sum tends to the first fraction alone, which is less than 1. Thus it is removable if the leading equation is an identity. Solving the two displayed moments near zero shows h_2 is regular there, while h_3 has at most a simple pole, with nonzero pole coefficient unless k=V c_1. At infinity both grow at most linearly, and the leading slope of h_3 is gamma=c_3 e_1/c_1>0. Consequently h_2 is affine and h_3=gamma U+beta+alpha/U. If alpha!=0, the third fraction
```
HU/(HU+h_3/d) = dH U²/((dH+gamma)U²+beta U+alpha)
```
has reduced denominator of degree two, whereas the leading identity would express it as a constant minus the second fraction, of reduced denominator degree at most one. Therefore alpha=0, hence k=V c_1. The moments now force h_2(0)=V e_2 and h_3(0)=c_3-4e_3. The slope of h_2 is V(c_2-e_2 gamma/e_3). Substituting these into the first constant equation and using c_1 c_2 c_3=e_1 e_2 e_3 gives (r-1)²(r+1)=0 for r=c_3/e_3. Positivity forces r=1, again impossible.

Each fixed-coordinate rational equation thus has finitely many roots, computable by clearing denominators. For justification of the behavior at zero in the second case, multiply the first moment by U before solving: the h_2 coefficient then has nonzero constant, while the second moment supplies the only possible 1/U term of h_3, namely e_3(c_1-k/V)/(U e_1). In the first case multiplying both moments by U gives a system invertible at zero.

Combining this result with the [other gap-prime cases](four-prime-asymmetric-repeated-gap-core-bound.md), the [outside-gap one-denominator case](four-prime-asymmetric-balanced-split-lift.md), and the [outside-gap two-denominator case](four-prime-asymmetric-two-denominator-core-bound.md) proves finite exact reconstruction at every fixed squarefree core when there is just one repeated prime. All of these bounds concern the restricted template only.
