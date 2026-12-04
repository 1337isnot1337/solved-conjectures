/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For n>=35, Erdős–Pach holds if runner-up / diameter <=.740,
improving .738. The unrestricted conjecture remains open.
Full target (Erdős–Fishburn, Conj. 4): every n>=5 distinct
planar sites determine a positive subdiameter distance
realized by at most n unordered pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Normalize diameter to 1. Only .738<r<=.740 needs checking.
Use the diameter graph reductions and incidence counts
of 8aab190, 3b3ffee and 577c5e6. Triangles, stars, the bare
C5, and double stars are already handled in this range.
This note improves the unstable cross-length comparison
in the triangle-free induced diameter matching branch.

1. NEW: correlated four-cross bound.
Write matching endpoints as +/-u/2 and m+/-v/2, with
unit u,v. Put w=|m| and delta=r^2-.5<=.0476.
The four squared cross lengths have form
  .5+w^2 + a*s + b*t + c*s*t,   s,t in {-1,1},
where a=-m dot u, b=m dot v, c=-(u dot v)/2.
Each cross length is <=r. Maximizing the two-term
averages with fixed s, t, or st shows that
  |a|,|b|,|c| <= delta-w^2.
Also |a|+|b|<=w*sqrt(2*(1+|u dot v|))<=1.48*w
by taking the norm of an appropriate signed sum of u,v.
In particular, every one of these cross lengths e obeys
  e^2 >= max(.5-3delta+4w^2, .5-delta+2w^2-1.48*w).
The first term, for w>=.0595, is at least .371361.
For 0<=w<=.0595, the second term is decreasing in w
and is at least .3714205. Both exceed .6093^2.
Thus all adjacent witness lengths exceed .6093 once
the same cluster scheme is established below. Using
only the four-square sum would give merely sqrt(.3572).

2. Updated matching geometry.
In the horizontal frame EW with v_y>0 we have
  |m_x|<=.0476, |v_x|<=.0952, v_y>.99545,
  |m_y|<.0524 and |m|<.071.
The last two inequalities follow from
v_y*|m_y|<=delta*(1+2delta) and the bound on |m_x|.
Each of N,S lies in both EW r-disks, so its
vertical coordinate has absolute value <.5456.
Since their vertical separation exceeds .99545,
the lower pin S=(x,-j) has j>.4498, and the upper
pin is above zero. Also |x|<=2delta<.096. These
bounds are symmetric in the matching edges.

For singly tied P=(-.5+s,t) about E=(.5,0), the
right branch is impossible by |P-m|<.5456 (it would
give .5<=P_x<.594 and hence |t|>.99, against |t|<.598).
Thus s=1-sqrt(1-t^2), and the actual pair-lens
inequality of 3b3ffee gives
  t^2/2 + (v_y-2|m_y|)|t| <= 4delta.
Consequently |t|<.193, s<.019 and |P-W|<.194.
These estimates extend between occupied arc extremes.
The longitudinal gap between opposite clusters
exceeds .962>r, so they are completely diameter-tied
and one on each axis is singleton. A site Q in an
adjacent cluster is in the two EW r-disks, hence
|Q_x|<=delta and |Q_y|<.5456. The exact difference
  |P-Q|^2-|W-Q|^2 = s*(1-2Q_x)-2t*Q_y
is less than 1-.740^2; adjacent clusters therefore
have no diameter edges. Since Q is itself within
.194 of its fixed pin, |Q_y|>.4498-.194=.2558.
In the exact angular derivative of 8aab190 the fixed-sign
vertical term has magnitude >.2558*.981 while the other
term has magnitude <.548*.193. This proves strict
monotonicity of adjacent distances in both index directions.

For double ties, use the two roots and the adjacent-
orientation Jensen bound from 3b3ffee. The outer root
has x>.5 since its x=(x+.5)/2+j*f(l), f(l)>1.25.
The inner root F has x<.5 and y>-.5456/2+.404*1.25>.193.
Along the near W arc, the distance from F is therefore
strictly decreasing in t. The same holds after swapping
the matching axes or reflecting as needed. Within a single
orientation there is at most one site, and opposite
orientations give a forbidden even cycle. Adjacent
orientations have horizontal separation at least
  2j*sqrt(1/(j^2+.25+x^2)-.25)-.5.
Bound |x| by .096 and evaluate at j=.4498: the lower
bound increases with j up to .5456 and exceeds .740.
The two sites would be diameter neighbors with a shared
diameter neighbor, a contradiction. So F is unique if
present. The far-cluster inheritance still holds since
|F-P|^2>1-2*.193>r^2 for F unit-tied to W. Both far
clusters are singleton.

The chord from F to its near fixed pin W has angle
acos(l/2)-atan(j/(.5-x)), positive since
atan(j/(.5-x))<pi/3<acos(l/2). By section 1, l>.6093.
The upper angle at j=.4498, .5-x=.596 and l=.6093
gives |F-W|<.607, below every adjacent witness.
As always, apply in the two near orientations.

3. Center and distance thresholds.
At the midpoint between the matching centers, the
projection bound of 8aab190 is still valid with
coefficient .6726. The drift correction is at most
.071*t+delta/2, where t is the norm of a point in the
four-pin lens. Hence t^2+(.6726-.071)*t<=r^2-.25+delta/2
implies t<.342. Bisect the pair directions as in 8aab190:
angular fixed-pin error <.504delta<.024, translating
each matched pair by at most .0355, hence pin error <.060.
Translations cancel on adjacent-pin midpoints. The
inner-root expression F=M+h*n has M within .024 of
-a*n0, a=1/(2sqrt(2)), h<.953, |h-a|<.601, and
|n-n0|<.340 since the displacement error is <.120.
Thus |F|<sqrt(.601^2+.354*.953*.340^2)+.024<.658.
Cardinal norms are below .555 from |P|^2=.25+s and
the midpoint shift .0355. Therefore zero-tied sites
are diameter isolates and the full core r-lens has
the bisected center in its interior.

For two lens points X,Y, w0=(X-Y)/2 is in each separately
centered lens, and |w0|^2+.6726*|w0|<=r^2-.25. Evaluation
at .3046 gives the central-lens diameter bound .6092.
It is STRICTLY below the new .6093 cross-length bound.
Intracluster distances (<.388) and fixed near fifth
chords (<.607) also cannot be witnesses. All remaining
arc and boundary contact hypotheses of 8aab190 hold.

4. NEW: use the single-witness sign identity quantitatively.
For at least two distinct witness lengths, the same
incidence budget gives a witness of multiplicity <=34.
For one witness the only case requiring attention
has F and one extra near cardinal point P beyond W.
The two swapped pairs on N,S as in 8aab190 give
  t*m_y=s*(.5-m_x).
If t>0, F is closer to P than to W. Otherwise t<0,
so j=v_y/2+|m_y|>.497. If |t|<=.170, then
|P-W|<.171, and using j>.497 in the same chord
angle comparison gives |F-W|<.560. Thus |F-P|<.731.
If |t|>.170 then
  |m_y|=(s/|t|)*(.5-m_x)
         >= (|t|/2)*(.5-m_x) > .085*.4524,
and j>.535. The stronger angle comparison gives
|F-W|<.525, and |F-P|<.525+.194<.738.
In either case the fifth runner-up pair is impossible.
The same single-witness incidence budget yields <=35
and completes the stated ratio cutoff. This last step
does not require bounding the extra chord solely by
4r^2-2, which was the limiting single-witness estimate.

Numerical experiment is not used as proof: below are
exact integer comparisons for the scalar bounds above.
Run: node correlated_cross_cutoff_740.mjs

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/8aab1908bb5cd9fb35a63454751cb812e057cffd
https://github.com/1337isnot1337/solved-conjectures/commit/3b3ffee501de58211d7532c441903247e5c35b10
https://github.com/1337isnot1337/solved-conjectures/commit/577c5e64a238316a7d20fe63b1be61dcde6bc769
https://github.com/1337isnot1337/solved-conjectures/commit/6e83d59969b1cd9d9cb0e50043b146782de2b428
*/
import assert from "node:assert/strict";
const M=1000000n,S=M*M,R=740000n,D=47600n,U=59500n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n===D*M && q(1480000n)===2n*(M+2n*D)*M);
ok(S/2n-3n*D*M+4n*q(U)===371361n*M && 371361n*M>q(609300n));
ok(S/2n-D*M+2n*q(U)-1480000n*U>q(609300n) && 4n*U<1480000n);
ok(q(995450n)<S-4n*q(D) && D*(M+2n*D)<52400n*995450n);
ok(q(D)+q(52400n)<q(71000n));
ok(q(545600n)>q(R)-S/4n && 995450n-545600n>449800n && 2n*D<96000n);
ok(545600n+D<594000n && 545600n+52400n<=598000n && q(94000n)+q(598000n)<S);
ok(q(193000n)+2n*(995450n-104800n)*193000n>8n*D*M);
ok(q(981000n)+q(193000n)<S && q(19000n)+q(193000n)<q(194000n));
ok(M-38000n>R && q(R)+19000n*(M+2n*D)+2n*193000n*545600n<S);
ok(M/2n+D<548000n && 255800n*981000n>548000n*193000n);
ok((4n*q(1250000n)+S)*q(R)<4n*S*S);
ok(404000n*M+2n*449800n*1250000n>S);
ok(404000n*1250000n-545600n*M/2n>193000n*M);
const Y=q(449800n),B=S/4n+q(96000n),T=Y+B;
ok(Y*(4n*S-T)>q(R+500000n)*T && 4n*B*S>q(q(545600n)+B));
ok(q(R)+2n*193000n*M<S && q(545600n)<3n*q(404000n));
for(const [j,co,si,L] of [
 [449800n,798190n,602390n,607000n],
 [497000n,768000n,640430n,560000n],
 [535000n,744160n,667990n,525000n]
]){
 const H=q(j)+q(596000n);
 ok(q(co)*H<q(596000n)*S && q(si)*H<q(j)*S);
 ok(304650n*co+952460n*si>S-q(L)/2n);
}
ok(q(304650n)+q(952460n)<S);
ok(2n*q(672600n)<(M-2n*D)*M);
ok(2n*(q(342000n)+(672600n-71000n)*342000n-q(R)+S/4n)>D*M);
ok(M*M<1008000n*995450n && 504000n*D<24000n*M && 24000n+35500n<60000n);
ok(8n*q(353500n)<S && 8n*q(354000n)>S && 2n*q(707100n)<S);
ok(4n*q(953000n)+q(609300n)>4n*S && 953000n-353500n<601000n);
ok(4n*60000n*M<340000n*707100n);
ok(q(601000n)*S+354000n*953000n*q(340000n)<q(658000n-24000n)*S);
ok(S/4n+19000n*M<q(555000n-35500n));
ok(342000n+658000n===M && 658000n<738000n);
ok(q(304600n)+672600n*304600n>q(R)-S/4n && 609200n<609300n);
ok(q(985000n)+q(170000n)<S && q(15000n)+q(170000n)<q(171000n));
ok(995450n/2n>497000n && 995450n*M/2n+85000n*452400n>535000n*M);
ok(560000n+171000n<738000n && 525000n+194000n<738000n);
console.log(k+" exact scalar checks passed");
