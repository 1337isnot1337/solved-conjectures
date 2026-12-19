# Unequal exponents at gap primes: the all-vanishing allocation

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This completes the small-excess root-distance classification from [the preceding note](four-prime-asymmetric-gap-all-bad-small-excess.md), not the polynomial template or the conjecture.

Keep its notation, so 0<A=a+2b-e<e, a>b>0, and now all three reductions vanish at the endpoints. Put r_i=v_l(F_i(0)), W_ij=v_l(x_i-x_j). The three left sides 2r_i+sum_{j!=i} W_ij are respectively 2b,a+b,a+b. Their exact necessary patterns are:

1. **All endpoint valuations equal.** Here r_i=r=A/3, W_12=W_13=b-r, W_23=a-r. This requires 3|A and b>=2r.
2. **Unique minimum.** A unique minimum of the r_i gives a strictly smaller left side than both others, since distances to the minimum have its valuation and the other distance has valuation at least the smaller remaining radius. Thus the minimum is index 1. Equality of the other two left sides then gives r_2=r_3=s. We get r_1=b/2, s=(A-b/2)/2 and W_23=e-b, requiring both valuations integral and b/2<s<=e-b.
3. **Two minima.** If two r_i equal the minimum r and the other is s>r, the two minimum indices have equal left sides, so they are indices 2,3. The equation at index 1 gives r+s=b. The sum s+2r=A gives r=a+b-e, s=e-a and W_23=a+b-3r. These require 0<r<s and a+b>=4r.

In particular A=3 forces all radii one and b>=2, and A=4 has just one possible pattern: a unique minimum implies b=2 and nonintegral s, while two minima with r=1,s=2 gives b=3, a>=4, e=a+2 and can in fact occur in the abstract system. Thus for A=4 the only possible allocation is (2,1,1) with b=3 and e=a+2. These are necessary local restrictions. For an arithmetic cross-check, I enumerated 93,247 triples of positive radii for e<=23 with 0<A<e and a>b. Solving for all three distances and requiring the ultrametric inequalities retained 698 triples, exactly those described by the formulas.

## A second root cluster fixes the two seed residues

In every all-vanishing case, the reductions also vanish at the nonzero seed residue t_0; thus each F_i has unit leading coefficient and simple roots in both classes. Write y_i for the l-adic root near t_0. Since D(y_i) is a unit, the same evaluation gives sum_{j!=i} v_l(y_i-y_j)=a+2b-a_i. Consequently
```
v_l(y_1-y_2)=v_l(y_1-y_3)=b,   v_l(y_2-y_3)=a.
```
The offset from y_i to t_0 has valuation a_i+v_l(q_i(t_0)), because its other root is in a different residue class and its leading coefficient is a unit. The y_1 offset has valuation at least a>b. Thus the y_2,y_3 offsets have valuation exactly b and agree after division by l^b modulo l. The reductions of F_2,F_3 are negatives, so their derivatives at the seed are opposite units. Taylor expansion now gives q_2(t_0)=-q_3(t_0) modulo l, both units. Substitution into the original endpoint-independent template identity at t_0 gives (t_0 q_2(t_0))²=1 modulo l. Hence the two lower-exponent quadratics specialize to **opposite inverse-seed residues** modulo l. This second-cluster argument requires all F_i to have a simple root at t_0 and does not itself need A<e.
