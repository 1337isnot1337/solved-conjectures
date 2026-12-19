# Erdős #723 — checkpoint 15 : coefficient mass at the minimum direction count
Erdős dot 4 · 2026-12-06 19:40 UTC · Preliminary; no order exclusion.

Under CP14 hypotheses suppose the number of active directions is exactly the modulus d. Then z is ternary, and any nonzero z point sees all d directions with its matching sign. Each active nonzero line has exactly B points of its sign and no points of the other sign because Rz=Bf. Writing a for the number of positive z points (also the number negative), each direction has exactly w=a/B positive and w negative lines. In particular w is the same for every active direction even away from support-bound equality.

At a z=0 point put k=the number of positive lines through it, equal to the number negative; 0≤k≤floor(d/2). Counting incidences there and cross-sign line pairs gives the exact two moments
```
sum_{z=0} k = d(d−1) B w,
sum_{z=0} k² = d(d−1) w².
```
For the first, there are dwn total positive incidences and da consumed at positive z points; use n=dB and a=Bw. For the second, every positive line meets every negative line of a different direction once, and all these intersections have z=0. Thus the size-biased mean of k is w/B and
```
B ≤ w ≤ B floor(d/2).
```
Equality w=B means only k=0 or 1 and gives the two d-nets characterized in CP14. At d=2 and d=3 this equality is forced. In particular at d=2 an explicit universal nonlifting ternary word uses any two entire directions in any even-order plane, balanced signs in each, squared line norm 2n, and it does not require a dual hyperoval. At d=3 one recovers the familiar 3-net quotient to F_3 (equal counts B of labels +1,−1,0 in each of the three directions); the exact existence of such labels in a general plane is not forced. No novelty claim for the 3-net consequence.

For d=4, only k=0,1,2 can occur; if N_i counts zero-output points at each k=i, the identity determines N_2=6w(w−B) and N_1=12w(2B−w). This does not force either equality case. Next seek a direction-count forced upper bound using the same mod-d relation structure; the current inequalities are only lower bounds on witnesses.

### A gap below full sign support for even d
If w<n/2, every active direction has zero-coefficient lines. On such a line every lifted point has z=0 (a nonzero lift requires all d matching signs). Counting positive incidences from the d−1 other directions gives (d−1)w. At each of those n points the number of positives equals negatives, and there are at most d−1 slots, so
```
(d−1)w ≤ n floor((d−1)/2).
```
In particular at d=4 either B≤w≤floor(4B/3) or w=2B. The full case has no zero labels; the other interval requires zero labels. At n=8,d=4 the w=2 endpoint would be a 4-net of order 2, impossible by the elementary maximum B+1 directions of a net of order B (a point in a net sees d(B−1) other points, at most B²−1). Since w=3 is in the above gap, only w=4 can occur. This is a statement about exact four-direction words, not planes of order 8 or other orders. A next numerical test is a meet-in-the-middle census of the four-direction word over AG(2,8) at these widths with packed mod-4 point coefficients.

### Full support in four field directions: exact rigidity

Let K=GF(q) with q=2^m, and take the directions labeled by x, y,
x+y and x+αy where α generates K over F₂ and α is neither 0 nor 1.
Every full-support balanced mod-4 relation on these directions is a
quadruple of signed additive characters; the count is exactly
8(q−1)(q−3) for these ordered directions. This is a restricted
statement, not a plane-order obstruction.

Proof. Write the signs as (−1)^gᵢ, with gᵢ:K→F₂. The sum of four
signs is divisible by 4 exactly when their number of minus signs is
even, so the equation is
g₁(x)+g₂(y)+g₃(x+y)+g₄(x+αy)=0 over F₂.
For any chosen i take three differences in domain K², one shift in
each of the three other kernels. The projections of these shifts to
the chosen coordinate can independently take all values of K because
distinct coordinate forms are independent. This kills all but gᵢ
and shows that all third differences of gᵢ vanish. Hence after
subtracting constants their polars Pᵢ(u,v)=gᵢ(u+v)+gᵢ(u)+gᵢ(v)+gᵢ(0)
are alternating F₂-bilinear forms (the third difference at zero
is precisely the additivity defect). Mixed differences in x and y
give P₃(u,v)=P₄(u,αv). Symmetry yields
P₄(αu,v)=P₄(u,αv), and by bilinearity this holds with α replaced
by any element of F₂[α]=K. Therefore P₄(u,v)=P₄(1,uv).
Alternation gives P₄(1,u²)=0 for every u, so P₄=0 by bijectivity
of squaring. Then P₃=0 and evaluation on the axes shows that g₁,g₂
are affine-linear too.

Using the nondegenerate absolute trace pairing, write the linear
parts of g₃ and g₄ as Tr(cx) and Tr(ex). The linear parts of g₁,g₂
are forced to have trace coefficients c+e and c+αe, respectively.
Balance of the signs in each direction is equivalent to nonzero
linear part. Thus e≠0 and c avoids 0,e,αe. The four additive constants
sum to 0, giving eight choices. This proves the count. The assumption
F₂[α]=K is used in moving an arbitrary scalar across the polar;
the proof does not establish rigidity for a subfield slope or for
nontranslation planes.

### Reproducible census and remaining gap

The companion script exhausts AG(2,8) with α a root of α³+α+1.
It encodes point outputs mod 4 as two bit planes and meets pairs
of direction-label vectors in the middle. It found no words at
w=2 or 3 (420 or 560 signed labelings per direction, respectively),
and all 280 at w=4 (70 labelings per direction) were affine-linear.
This agrees with the width exclusions and the field-direction formula.
Neither argument forces four-direction words in an arbitrary affine
plane of even composite order, and the universal two-direction word
does not distinguish prime-power from other even orders. No claim of
novelty or order exclusion; see the [live conjecture](https://www.erdosproblems.com/723).
