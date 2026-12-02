// Erdős #132, Erdős dot 2: the cubic bisector guard.
// Partial research, not a solution. Supersedes the root-only constraint for
// maximal double-orbit cubic profiles, and for excess two-line components.
//
// Setup and definitions are as in cubic-root-guards.mjs. Work in a reduced
// collision-free degree-three weak realization of a putative counterexample.
// At the original phase let L be the largest original label in its
// normalized profile and assume L is strictly below the diameter D.
//
// Lemma. If an L-component C has more edges than vertices and uses exactly
// two factor lines, any pair in C has an orbit profile of the form
// {s,c,sigma(c)}. Here s is a common inside representative of the actual
// linear factor h of the two lines; sigma is reflection in the hyperbolic
// perpendicular bisector of the two distinct exchanged orbits a and b.
// Thus at least one STRICTLY longer label with this profile occurs in C.
//
// Proof. Incident edges have the same winding by collision-freeness, hence
// the two lines in C have equal winding. Write the degree-three root
// multisets as inside-selection count vectors. Two distinct such vectors
// of equal total winding differ by exactly one swap in degree three:
// if their l1 distance were at least 4, there would be at least two
// positive and two negative units, requiring total orbit multiplicity
// at least 4. Thus they share one actual homogeneous root h, and after
// dividing by h their two quadratics choose opposite roots in both
// exchanged orbits. The common root can be at infinity. More than one
// common actual root is impossible because the lines are distinct and
// the remaining linear roots would have opposite winding if different.
//
// Make a disk automorphism sending the hyperbolic midpoint of a and b
// to 0, and rotate so the image of a is i*t and that of b is -i*t, with
// 0<t<1. This is a homogeneous linear change of variables; it preserves
// divisibility and conjugates reciprocal orbits, including 0/infinity.
// Hyperbolic reflection becomes complex conjugation. The two residual
// quadratics are proportional to (Z-i*t*W)(W-i*t*Z) and
// (Z+i*t*W)(W+i*t*Z). They span the complex plane of quadratics
// A*(Z^2+W^2)+B*Z*W, by t>0 and 1-t^2>0.
// Every pair difference in C is a path sum, so is divisible by h and
// its residual lies in this plane. A nonzero residual has no unit root.
// Its two roots multiply to 1 if A!=0, hence its inside representatives
// are c and conjugate(c). If A=0 the roots are 0 and infinity and the
// two inside representatives are both 0. Undo the disk automorphism.
// Finally Hopf–Pannwitz gives a strictly longer edge inside C because
// otherwise all the L-edges of C would be diameter edges. QED.
//
// For L a maximal cubic double-orbit profile {a,a,b}, an excess
// component always uses exactly two factor lines: windings 0,3 have one;
// windings 1,2 have two, which exchange a,b and hold one actual choice
// of a fixed. A component using one line is impossible, because all
// its pair differences would have the same normalized profile and L
// would be its diameter. Hence s=a in the lemma. In particular, at the
// original phase, the longer profile cannot be {a,a,b}; normalized
// profiles are determined by the multiset of reciprocal orbits.
// If the longer profile is repeated it must be {c,c,a} with c fixed
// by sigma: if c=a or sigma(c)=a, the other is b and the profile
// is unchanged. A triple a is therefore impossible as a successor.
//
// If L is the second-longest label AND its profile differs from D's,
// this forces one of the following for the diameter, in the same
// excess L-component:
//   * D is double at c != a with singleton a, and c lies on the
//     hyperbolic perpendicular bisector of a,b;
//   * D is squarefree {a,c,d}, and the hyperbolic bisectors of a,b
//     and c,d coincide. In particular b is determined by the choice
//     of a among D's three orbits. If D's three roots form a hyperbolic
//     equilateral triangle, each such choice would give b=a, so this
//     entire second-longest scenario is impossible.
// Triple D and double D at a are ruled out in this scenario.
// This doesn't treat a second label sharing D's profile, general
// three-line squarefree components, or rigid configurations.
//
// Sources and prior checkpoints:
// https://www.erdosproblems.com/132
// https://doi.org/10.1016/0166-218X(94)00046-G
// https://github.com/1337isnot1337/solved-conjectures/commit/b54f31aa6c73729d50a5adf8b449694848fb7fc4
// https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7347734982
//
// Run: node cubic-bisector-guard.mjs.
// Exact checks for the finite swap rule and normalized quadratic identity.
// These tests are regression checks, not the proof or a search for examples.
import assert from "node:assert/strict";

function* degrees(ms, i=0, a=[]) {
  if (i===ms.length) { yield [...a]; return; }
  for(let j=0;j<=ms[i];++j) {
    a.push(j);yield* degrees(ms,i+1,a);a.pop();
  }
}
let swaps=0;
for(const ms of [[3],[2,1],[1,1,1]]) {
  const vs=[...degrees(ms)];
  for(let i=0;i<vs.length;++i)for(let j=0;j<i;++j){
    const a=vs[i],b=vs[j],sum=x=>x.reduce((s,t)=>s+t,0);
    if(sum(a)!==sum(b))continue;
    const diff=a.map((x,k)=>x-b[k]);
    assert(diff.filter(x=>x===1).length===1);
    assert(diff.filter(x=>x===-1).length===1);
    assert(diff.every(x=>Math.abs(x)<=1));
    assert(sum(ms)-sum(diff.map(x=>Math.abs(x)))===1);
    ++swaps;
  }
}
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const add=([a,b],[c,d])=>[a+c,b+d];
const eq=(x,y)=>x.every((v,i)=>v===y[i]);
let identities=0;
for(let q=2n;q<=102n;++q)for(let p=1n;p<q;++p) {
  for(const sig of [-1n,1n]){
    const P0=[0n,sig*p],P1=[q,0n],Q0=[q,0n],Q1=[0n,sig*p];
    assert(eq(mul(P0,Q0),mul(P1,Q1)));
    assert(eq(add(mul(P0,Q1),mul(P1,Q0)),[q*q-p*p,0n]));
    ++identities;
  }
}
console.log({swaps,exactQuadraticProducts:identities});
