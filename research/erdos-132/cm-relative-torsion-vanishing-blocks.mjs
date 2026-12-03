/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full Erdős–Pach distance conjecture: every n>=5 distinct
planar sites determine a positive subdiameter distance
on at most n unordered pairs (Erdős–Fishburn, Conjecture 4).
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132 and /forum/thread/132
https://arxiv.org/html/2505.04283v5
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

RELATIVE TORSIONIZATION THEOREM. Realize the normalized points
as Laurent polynomials P_i(X) over a CM field, evaluated at
an original tuple t on the unit circle in each variable.
The runner-up distance is normalized to 1. Suppose its
unit graph has an overfull component C with a spanning tree
whose edge differences are monomials c_e X^u_e with c_e a
root of unity. Fix one of its exponents u_0 and let U be
the integral span of u_e-u_0 across those tree edges.

Form all squared-distance tie polynomials H between pairs
whose original squared distances coincide, and between
squared unit distances and the constant 1. These are defined
using * (coefficient conjugation, variable inversion);
each satisfies H(t)=0. For each H, partition its actual
nonzero Laurent terms into blocks each of whose sums is zero
at t. Such a partition always exists (one block), but finer
blocks can matter. Let B be the lattice spanned by differences
of exponents within individual blocks, across all H. Write
B_sat and U_sat for their rational spans intersected with
the ambient integer lattice.

If every t^b for b in B is algebraic with all conjugates
of absolute value 1, and t^a is a root of unity for every
a in B_sat intersect U_sat, the original configuration
satisfies #132. Arbitrary distance ties may be genuinely
nonformal in the original variables. The original point
coordinates need not themselves lie in a CM field.

For an input CM configuration the monomial representation
is never a restriction: choose a unit spanning tree in each
component, use one angular variable per tree edge, and fix
the original component roots as constant CM coefficients.
The original phases then automatically have all conjugates
of absolute value 1. Existing economical encodings, such as
the ideal-based parameterization in 0bbd125, often give
smaller Laurent systems. A sufficient criterion in that
arithmetic setting is a partial peel whose residual support
spans B_Q transverse to U_Q. Full peeling is not required.
More generally, if the two spans intersect, test that the
ideal valuation matrix kills the intersection; a phase with
all conjugates on the circle is torsion exactly when it
has zero valuation at every finite prime, by Kronecker.

PROOF.
1. A block supported in a coset gamma+B stays zero if we
change t to t' while preserving all monomials on B: each
term is multiplied by the common factor (t'/t)^gamma.
This proves exact tie preservation and holds simultaneously
for every block in every H. Use B_sat instead of B; its
values at t are algebraic with all conjugates on the circle
because positive integer powers already have that property.

2. Let J=B_sat intersect U_sat. It is primitive in U_sat,
so select an integral complement U_1 in U_sat. Combine a
basis of B_sat, a basis of U_1, and extra integer vectors
whose rational span complements B_Q+U_Q. These vectors form
a basis of a finite-index sublattice of the ambient lattice.
Keep the character values on the B_sat basis exactly the
original values, and retune the other basis values to roots
of unity arbitrarily close to their original values. This
assignment extends to values t'_j arbitrarily close to the
original tuple: for the ratio of new to old basis values
take small real angular arguments and solve the invertible
integer basis matrix for angular changes in ambient
coordinates. Each new parameter is algebraic and all its
conjugates have modulus 1, since an integer power of it is
a product of the prescribed basis values, each of which
has that property. On U_sat its character now takes only
roots-of-unity values: this holds on U_1 by construction
and on J by the intersection condition. Conversely any
assignment preserving B_sat and taking U_sat to torsion
requires torsion values on J. The intersection condition
is exact for this simultaneous freezing and specialization.

3. All Laurent coefficients and specialized parameters now
lie in a CM compositum: for each parameter conjugation is
inversion, which commutes with every embedding; this also
holds on the coefficient field, so holds on their generated
field. The specialization can be chosen so close that
distinct original sites stay distinct and all strict orderings
between distance labels persist. Ties including the unit
normalization are preserved by part 1. In the specialized
component, rotate the entire set by the inverse direction
of the anchor tree edge c_0*(t')^u_0. Every other tree
edge in C becomes a root-of-unity direction, by the
relative torsionization on U. Then all differences between
sites of C are algebraic integers (sums along tree paths).
In particular each actual unit difference in C is integral,
even for edges not in the tree. Kronecker gives root-of-unity
ratios throughout C, since the specialized field is CM.
The theorem of aa1579246230fa814f3b2d8385206b86b087ec37
now gives a rare subdiameter label, and the same label
class has the same multiplicity in the original. No rare
label is assumed to survive an approximate equality.

EXACT SEARCH FOR TIE-PRESERVING CONNECTED SUBTORI.
For fixed t and a saturated lattice L, the translate of its
annihilator (the connected torus preserving the phases
on L) lies in every tie zero set if and only if each fiber
of each H's support modulo L has zero sum at t. Indeed the
restriction is a trigonometric polynomial with distinct
characters indexed by those fibers; Fourier independence
proves the converse to part 1. Any such fiber can be split
into inclusion-minimal nonempty zero-sum blocks by repeatedly
taking a minimal block and deleting it. Consequently one can
search all minimal vanishing partitions across H: each gives
a saturated B whose torus preserves ties, and any other
tie-preserving connected torus is contained in one so
obtained. Searching these blocks is complete for this
method (exponential in a sparse equation's term count, not a
claim of efficient global enumeration). This can find
transverse lattices invisible to an estimate based only
on the span of all exponents of an unpeeled H.

EXACT DIAGNOSTIC EXAMPLE. Put X=uv and Z=u/v, and at the
original tuple take u=(3+4i)/5, v=1. Then
 H = |(1+Z)(1+X)|^2 - |(1+Z)(2-2X)|^2
   = (2+Z+Z^-1)(-6+5X+5X^-1).
The 9 terms span both directions, and H is a genuine
nonformal tie. Each of its three blocks of fixed Z exponent
vanishes at the original tuple. Thus freeze X, not Z:
the residual lattice is the diagonal and the target
exponent (1,-1) is transverse. One can retune Z to nearby
roots of unity exactly, lifting by u'=(XZ')^(1/2),
v'=(X/Z')^(1/2) with the nearby branches. Conversely
adding the independent tie -6+5Z+5Z^-1 forces the
Z exponent into every tie-preserving lattice, and Z is
non-torsion; this is an explicit obstruction to retuning it.
These are diagnostics for the tie method, not configurations
claimed to settle the original conjecture.

SCOPE. A hypothetical counterexample must retain a non-torsion
relative direction in each overfull unit component under
every such tie-preserving specialization. The proof does not
establish that every configuration has a compatible block
lattice, so unrestricted #132 remains open.
*/
import assert from "node:assert/strict";
const add=([a,b],[c,d])=>[a+c,b+d];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const pow=(z,k)=>{let y=[1n,0n];while(k-->0)y=mul(y,z);return y;};
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const sub=(a,b)=>[a[0]-b[0],a[1]-b[1]];
const cross=(a,b)=>a[0]*b[1]-a[1]*b[0];
const rank=V=>V.every(v=>!v[0]&&!v[1])?0:V.every(a=>V.every(b=>cross(a,b)===0))?1:2;
const q=[3n,4n],qc=[3n,-4n];
function calcVec(terms,evalExponent){
  const M=Math.max(...terms.map(({v})=>Math.abs(evalExponent(v))));
  return terms.map(({v,c})=>{
    const k=evalExponent(v);
    return mul([c*5n**BigInt(M-Math.abs(k)),0n],pow(k<0?qc:q,Math.abs(k)));
  });
}
function minimalPartitions(V,trace){
  const m=V.length, N=1<<m, zero=[0n,0n],vals=[zero],iszero=[true];
  for(let mask=1;mask<N;mask++){
    const low=mask&-mask,i=31-Math.clz32(low);
    vals[mask]=add(vals[mask^low],trace[i]);iszero[mask]=!vals[mask][0]&&!vals[mask][1];
  }
  const minimal=[];
  for(let mask=1;mask<N;mask++)if(iszero[mask]&&!minimal.some(a=>(a&mask)===a))minimal.push(mask);
  function enumerate(mask){
    if(!mask)return [[]];
    const low=mask&-mask;
    return minimal.filter(a=>(a&low)&&(a&mask)===a).flatMap(a=>enumerate(mask^a).map(p=>[a,...p]));
  }
  return enumerate(N-1).map(part=>part.flatMap(mask=>{
    const xs=V.filter((v,i)=>mask&(1<<i));return xs.slice(1).map(v=>sub(v,xs[0]));
  }));
}
let transforms=0,partitions=0,transverse=0;
for(let a=1;a<=3;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=1;d<=3;d++){
  const A=[a,b],Z=[c,d],J=cross(A,Z);
  if(!J||gcd(a,b)!==1||gcd(c,d)!==1)continue;
  // Original t_j=q to the integer power L_j. Require t^A=q
  // (the nonformal identity), and t^Z non-torsion (not zero power).
  let L=null;
  for(let x=-4;x<=4&&!L;x++)for(let y=-4;y<=4;y++)
    if(a*x+b*y===1&&c*x+d*y!==0){L=[x,y];break;}
  if(!L)continue;
  const exponent=v=>v[0]*L[0]+v[1]*L[1];
  const H=[];
  for(const [i,w] of [[-1,1n],[0,2n],[1,1n]])
  for(const [j,z] of [[-1,5n],[0,-6n],[1,5n]])H.push({v:[i*c+j*a,i*d+j*b],c:w*z});
  const V=H.map(t=>t.v);assert(rank(V)===2);
  const P=minimalPartitions(V,calcVec(H,exponent));
  assert(P.length&&P.some(B=>rank(B)===1&&B.every(v=>cross(v,A)===0)));
  for(const B of P){
    partitions++;
    if(rank(B)===1&&rank([...B,Z])===2)transverse++;
  }
  transforms++;
}
assert(transforms>0&&transverse>=transforms);
// Add the independent nonformal Z tie at (u,v)=(q,1).
const h=A=>[[-1,5n],[0,-6n],[1,5n]].map(([j,c])=>({v:A.map(x=>j*x),c}));
const A=[1,1],Z=[1,-1],exp=v=>v[0];
const H1=h(A),H2=h(Z);
const P1=minimalPartitions(H1.map(t=>t.v),calcVec(H1,exp));
const P2=minimalPartitions(H2.map(t=>t.v),calcVec(H2,exp));
assert(P1.length===1&&P2.length===1&&rank([...P1[0],...P2[0]])===2);
console.log({transforms,partitions,transverse,independentTieBlocksRetuning:true});
