/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For n>=35, the Erdős–Pach distance conjecture holds
when the diameter graph is a double star and isolates
and the runner-up/diameter ratio is at most .731.
This exceeds the previous general cutoff .712, but
does not raise that general cutoff: induced diameter
matchings still limit it.

Full target: every set of n>=5 distinct planar points
determines a positive subdiameter distance with at
most n realizing pairs (Erdős–Fishburn Conjecture 4).
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Normalize the diameter to 1 and write r for runner-up.
The established square cutoff covers r<=1/sqrt(2).
Both parts of the double star have at least one leaf.
Use the center coordinates (0,0),(1,0), as in the
double-star proof of 63976f7. Every isolate is in
the four-disk radius-r lens K cut out by the centers
and the most extreme angular leaf of each side.
Here is a sharper estimate for its diameter.

1. Height bound retained, with a wider cosine interval.

In the notation of 63976f7 the maximum permitted
absolute leaf angle is psi=2asin(r/2)<45 degrees.
The simultaneous leaf angles have the same sign
(reflect to make them positive). The mixed leaf
distance square is decreasing in each angle
(derivative -4 sin(beta/2) cos(alpha+beta/2));
comparing with the opposite leaf at psi gives the
same cosine upper bound
  1/4+sqrt((1-r^2/4)*(1-1/(4r^2))).
Thus both extreme-angle cosines lie in [.7328,.9324]
when 1/sqrt(2)<=r<=.731. For the upper bound use
1-r^2/4<=7/8 and maximize the second factor at .731.
On this cosine interval the concavity endpoint check
gives sqrt(1-t^2)>=1.851-1.599*t.

If u is the average cosine of the two extreme
leaves, their horizontal gap gives u<=(1+r)/2.
Averaging squared distances to these leaves yields
for every isolate-lens height y
 y >= 1.851-1.599*u - sqrt(r^2-(u-1/2)^2)
   >= 1.0515-(.7995+sqrt(3)/2)*r.
For the first bound the midpoint of the two leaf
centers has height at least 1.851-1.599*u; the
radius of the midpoint disk is at most the displayed
radical because the leaf separation is at least its
horizontal component 2u-1. For the second bound,
the expression is decreasing in u: the derivative
of the negative radical is at most 1/sqrt(3) on this
range, less than 1.599.
Put b=(.7995+sqrt(3)/2)*r-1.0515, so 0<b<.1661.

2. Exact extremal diameter of the truncated two-disk lens.

Let h=sqrt(r^2-1/4), so h>=1/2>b. Inside the
intersection of the two r-disks about the centers,
the horizontal slice at height y is
 [1-sqrt(r^2-y^2), sqrt(r^2-y^2)]
for -h<=y<=h. Truncate it to y>=-b. For any two
heights on the same side of zero, move the one
with smaller absolute value to zero when maximizing
the possible distance. This increases both the
vertical separation and the largest horizontal
separation of the two slices. It therefore suffices
to maximize over heights t and -s with 0<=t<=h and
0<=s<=b. Put F(w)=sqrt(r^2-w^2). The exact squared
maximum at those heights is
  (F(t)+F(s)-1)^2 + (t+s)^2.
Half its derivative in t is
  s + t*(1-F(s))/F(t) >= 0,
and the symmetric derivative in s is nonnegative
as well (F<=r<1). Thus the maximum is attained at
t=h, s=b, and the square of the diameter is
  (sqrt(r^2-b^2)-1/2)^2+(h+b)^2
    = 2r^2 - sqrt(r^2-b^2)+2hb.
In particular diam(K)<r if
  r+2*(h/r)*b < sqrt(1-(b/r)^2).
On the full interval the left side increases and
the right side decreases: b>0 increases, as do
h/r and b/r. At r=.731, h<.534 and b<.1661 give
the strict comparison
  (.731^2 + 2*.534*.1661)^2 < .731^2-.1661^2.
Thus the four-disk lens cannot contain an r-pair.

3. Reuse the short-chord count.

The width of K is <=.462 and its height is <.7001,
so by total variations of horizontal and vertical
coordinates its perimeter is <2(.462+.7001)<3.
The leaf-contact and exterior r-pair counts of
63976f7 need only psi<45 degrees, r<1, 1-r^2<r
(in the two-leaf subcase), and diam(K)<r. They
leave at least 29 boundary isolates and at most
one interior isolate at n>=35 if r is rich.
The short-chord proof then uses d<3/29<1-r and
d<sqrt(3)*r-1, both valid up to the new cutoff.
Therefore a positive subdiameter distance of
multiplicity <=n exists, as asserted.

The truncation itself is not strong enough to push
much beyond .731 using this height estimate; a
stronger bound should use the two outer leaf disks'
horizontal restrictions, not only their lower bound
on height. This establishes no new result for induced
diameter matchings. Full conjecture remains open.

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/63976f72110be3a4d037fc278d004f36a68a6fb9
https://github.com/1337isnot1337/solved-conjectures/commit/a7308d1f9df7a84bd22df1b509a2d88d79c9a0a0

Run: node double_star_truncated_lens.mjs
*/
import assert from "node:assert/strict";
const S=100000n,R=73100n,B=16610n,H=53400n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(2n*q(R)<4n*(S-73280n)*S);
ok(2n*q(73280n)>q(S));
ok(7n*(4n*q(R)-q(S))*q(S)<32n*q(R)*q(68240n));
for(const a of [73280n,93240n]) {
 const num=1851n*S-1599n*a;
 ok(num>0n);
 ok(q(num)<1000000n*(q(S)-q(a)));
}
ok(q(86610n)>3n*q(S)/4n);
ok(q(86600n)<3n*q(S)/4n);
ok(2n*q(70710n)<q(S));
ok((79950n+86600n)*70710n>105150n*S);
ok((79950n+86610n)*R<(105150n+B)*S);
ok(q(H)>q(R)-q(S)/4n);
ok(q(q(R)+2n*H*B)<(q(R)-q(B))*q(S));
ok(2n*R-S===46200n);
ok(H+B===70010n);
ok(2n*(46200n+70010n)<3n*S);
ok(3n*S<29n*(S-R));
ok(2n*q(32n)<3n*q(29n));
console.log(k+" exact inequalities checked");
