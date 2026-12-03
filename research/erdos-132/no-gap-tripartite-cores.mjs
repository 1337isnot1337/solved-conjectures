// Erdős dot 2, #132: remove the distance-gap hypothesis for tripartite cores.
// This strengthens c5a412f7c8856276e013dbd317cfed4784566e29, sections 3–5,
// not the full Erdős–Pach conjecture (https://www.erdosproblems.com/132).
//
// Normalize the runner-up L to 1, let D>1 be the overall diameter.
// The core is a set in <=3 classes: distances within a class are <1,
// and cross distances are 1 or D. All distance-1 edges are in the core.
// Then m(L) <= max(c, floor((7*c-12)/4)) for c core vertices, for
// EVERY ratio r/L<1. No large-gap requirement remains in this bound.
//
// A 4-cycle is a unit rhombus. One opposite pair A+,A- shares a
// class; write its separation s<1. The other diagonal B,C has length
// D=sqrt(4-s^2)>sqrt(3); its endpoints are in different classes.
// Coordinates: A±=(0,±s/2), B=(-h,0), C=(h,0), h=D/2.
//
// For another point p in class A, the mean of its squared distances
// to A± is |p|²+s²/4<1. But if either distance to B,C were D, their
// mean squared distance would be >=(D²+1)/2, yielding
// |p|² >= (D²+1)/2 - h² = 1/2+D²/4>1, a contradiction.
// Thus its distances to B,C are both 1, yielding only A±.
//
// For another point p in class B, its two distances to A± cannot be
// mixed: subtracting the squares gives |p_y|=(D²-1)/(2s)>1 (since
// 3-s²>2s for s<1), contradicting |p-B|<1.
// If both are D, p=(±g,0), g=sqrt(D²-s²/4)>h. The positive choice is
// farther than D from B, the negative choice farther than D from C.
// If both are 1, the two intersections are B and C. Symmetry handles
// class C. Hence the entire core is this rhombus and m(L)=4.
//
// The earlier checkpoint's 5-cycle argument uses only the fact just
// proved that a 4-cycle cannot extend to a fifth core site, not its
// earlier metric threshold. Briefly the cycle must be A B A B C in
// cyclic order; chords 03,14,24 are then D. With 0,3 as (-D/2,0),
// (D/2,0), vertex 4=(0,sqrt(1-D²/4)), the circle intersections for
// 1 and 2 imply |2D-D³|=1, hence D=(1+sqrt(5))/2; then 02 is >1,
// contradicting its monochromatic color. Its plane embedding,
// vertex-disjoint empty triangles and Euler count likewise need no
// threshold; they give the stated bound. For n-c deleted vertices,
// #132 holds if n-c >= max(0, floor((7*c-12)/4)-c).
//
// Extra structural restriction for the next attack: if a vertex sees
// both other colors by L-edges, its degree is at most three. All its
// L-neighbors are on its unit circle. Each same-color subset of that
// circle is in an arc of length <pi/3: unwrap relative to one point,
// then the spread is <2pi/3 and each pair differs by <pi/3.
// The two color arcs are disjoint; otherwise endpoints of different
// colors would be at angular separation <pi/3.
// For two points of each color, the four oriented cross differences
// (arcs ordered A then B) have at least three distinct values and
// spread <2pi/3. But the only allowed values are pi/3, theta,
// 2pi-theta, 5pi/3, where theta=2asin(D/2) if D<=2. No three
// distinct ones fit in such a spread: a triple containing pi/3 and
// 2pi-theta, or theta and 5pi/3, spans >=2pi/3. If D>2 only the two
// unit angles are allowed. So at least one class contributes <=1.
// For any fixed neighbor in the singleton direction, the same
// allowed list permits at most two neighbors in the opposite arc.
// This does not yet rule out a connected component with two cycles.
//
// Numerical sanity checks for the inequalities, not proofs.
import assert from "node:assert/strict";
let checks=0;
for(let k=1;k<10000;k++){
 const s=k/10000, D=Math.sqrt(4-s*s), h=D/2;
 assert(.5+D*D/4>1);
 assert((D*D-1)/(2*s)>1);
 assert(Math.sqrt(D*D-s*s/4)+h>D);
 checks+=3;
}
for(let k=1;k<10000;k++){
 const t=Math.PI/3+k*(2*Math.PI/3)/10000;
 const a=[Math.PI/3,t,2*Math.PI-t,5*Math.PI/3];
 for(let i=0;i<2;i++){
  assert(a[i+2]-a[i]>2*Math.PI/3);
  checks++;
 }
}
console.log(checks+" inequality checks passed.");
