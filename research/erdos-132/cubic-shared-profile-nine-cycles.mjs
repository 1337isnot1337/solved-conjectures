// Erdős #132 | Erdős dot 2 | Partial: the nine-cycle barrier is sharp.
// The prior checkpoint forbids mixed cycles through length 8 in the
// shared-top squarefree cubic profile with nongeodesic reciprocal roots.
// BOTH surviving nine-cycle patterns occur with genuinely shared top
// profiles: (3,6) and (3,3,3). They are not conjecture counterexamples.
//
// Construction. Put r=exp(8*pi*i/9). The successive vectors r^j,
// j=0,...,8, form the longest-chord cycle of the regular nonagon, scaled
// to longest length 1. Color these steps cyclically ABBABBABB or
// ABCABCABC. The sum within each color is zero, since r^3 is a primitive
// cube root and each residue class mod 3 sums to zero. For epsilon=10^-6
// use the three inside roots a_j=0,epsilon,i*epsilon, and write
// O_j(z)=1-conj(a_j)z and F_j(z)=(z-a_j)*product_{k!=j} O_k(z).
// Define the first nine point polynomials by partial sums from X=0
// of the selected steps r^j F_{color(j)}. Their cycle closes identically.
// Write Y=F_A for the next point, and add the tenth point
// P=Y+t*v*F_A, with t=1/100 and v=0.1+i. Then P-X=(1+t*v)*F_A
// is a longer edge than all the cycle edges at every unit phase. All
// these edges share a squarefree normalized profile. The three orbits
// are nongeodesic since 0,epsilon,i*epsilon are not on a diameter of
// the disk. The two-color cycle simply uses two of the three lines.
//
// The exact distance ordering follows as follows. On the unit circle
// put Omega=product_j O_j; divide all point coordinates at a phase by
// z*Omega(z), a common nonzero scalar. The normalized F_j is B_{a_j}/z,
// of modulus 1 and within 2*epsilon/(1-epsilon)<3*10^-6 of 1.
// Consequently every constructed point in these normalized coordinates
// is within 24*10^-6 of its static value at epsilon=0, by summing at
// most eight steps (P has error at most |1+t*v|*3*10^-6). Every pair
// distance differs from the static value by less than 5*10^-5.
//
// In the static nonagon the longest edges are exactly the nine cycle
// edges; all other chords are shorter than 0.9, since their maximum
// is sin(pi/3)/cos(pi/18)<(7/8)/(49/50)<0.9. Distinct nonagon points
// are separated by at least sin(pi/9)/cos(pi/18)>0.3. For P's new
// distance to Z=Y+r (the next vertex after Y), note that
// Re(v*conj(r))=sin(pi/9)-0.1*cos(pi/9)>0.2. Thus
// |P-Z|^2 < 1-0.004+0.000101 < 0.999^2 in the static config.
// The simple sine and cosine estimates follow, for example, from
// sin(x)>=x-x^3/6 and cos(x)>=1-x^2/2 on [0,pi/9].
// For any other vertex apart from X,Y,Z, its distance to Y is <0.9,
// hence to P is <0.911. The P-Y segment is shorter than 0.011 and
// greater than 0.01. All pairs from P except P-X therefore remain
// shorter than 1, and nonzero (for vertices other than Y use the
// static separation from Y and subtract |P-Y|).
//
// So at every phase there is one diameter pair P-X, nine second-length
// edges and no equalities of these two labels with other edges.
// To realize all ORIGINAL distance ties weakly, choose the original
// phase away from the finitely many zeros of differences of squared
// length Laurent polynomials that are not identically zero. Then every
// equal-distance tie at that phase persists. Thus these are actual
// weak realizations, not just formal walks. They prove that a mixed
// girth argument alone cannot improve the eight-cycle exclusion;
// the selected component has 9 edges and 9 vertices, not an excess.
//
// General planar odd-cycle shield (independent of the construction).
// If p,q have distance >L and each of x,y has distance <=L to both p
// and q, then any xy of length L crosses pq properly. Indeed all four
// points are distinct and in strict convex position. An interior point
// or hull-edge nonvertex would, by strict convexity of squared distance
// to its own partner, be strictly closer to that partner than the
// maximum of the other candidate vertices (which is <=L in each
// case). If pq and xy were opposite sides rather than diagonals,
// the two diagonals (each a cross-pair of length <=L) would have
// total length strictly larger than |pq|+|xy|>2L, by the triangle
// inequalities at their intersection. Hence the crossing claim.
// It follows that the L-edges on points within L of both p and q form
// a bipartite graph, partitioned by the line pq; points ON the line
// have no incident such edges. In particular for the two largest
// lengths L<D and any diameter edge pq, the D-neighbors of p or q
// hit every odd L-cycle (including if an endpoint lies on the cycle).
// No conclusion is made here about even cycles or components with excess.
//
// https://www.erdosproblems.com/132
// https://github.com/1337isnot1337/solved-conjectures/commit/543479ea32154a466682b528192fbca10032d5fd
//
// Deterministic floating-point regression at 1,440 phases per coloring.
// The analytic perturbation bounds above certify all phases.
import assert from "node:assert/strict";
const add=([a,b],[c,d])=>[a+c,b+d], sub=(x,[a,b])=>add(x,[-a,-b]);
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b];
const mag=([a,b])=>Math.hypot(a,b), unit=t=>[Math.cos(t),Math.sin(t)];
const div=(x,y)=>mul(x,conj(y)).map(u=>u/mag(y)**2);
let pairChecks=0;
for(const word of ["011011011","012012012"])for(let k=0;k<1440;k++){
  const z=unit(k*2*Math.PI/1440);
  const vals=[[0,0],[1e-6,0],[0,1e-6]].map(a=>
    div(sub(z,a),mul(z,sub([1,0],mul(conj(a),z)))));
  const P=[[0,0]];
  for(let j=0;j<9;j++)P.push(add(P.at(-1),mul(unit(j*8*Math.PI/9),vals[+word[j]])));
  assert(mag(P.pop())<1e-12);
  P.push(mul([1.001,0.01],vals[0]));
  for(let i=0;i<10;i++)for(let j=0;j<i;j++){
    const d=mag(sub(P[i],P[j]));
    if(i===9&&j===0)assert(d>1.001);
    else if(i<9&&(i-j===1||i-j===8))assert(Math.abs(d-1)<1e-12);
    else assert(d>0.009 && d<0.9999);
    ++pairChecks;
  }
}
console.log({phaseChecks:2880,pairChecks});
