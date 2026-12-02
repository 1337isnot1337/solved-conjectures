import assert from "node:assert/strict";
// Erdős #132 two-mode reduction: exact Hermitian evaluation and basis-change checks.
// Arithmetic sizes in these templates are small enough for exact integer Number operations.
const add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-a,-b];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b];
const dot=(a,b)=>add(mul(a[0],b[0]),mul(a[1],b[1]));
const norm=v=>mul(v,conj(v))[0], zero=v=>norm(v)===0;
const H=([f,g])=>[norm(f),norm(g),...mul(f,conj(g))];
function det(M) {
  if(M.length===1)return M[0][0];
  return M[0].reduce((v,a,i)=>v+(-1)**i*a*det(M.slice(1).map(r=>r.filter((_,j)=>i!==j))),0);
}
const phases=[[1,0],[-1,0],[0,1],[0,-1]];
let generic=0, mixed=0, projections=0;
for(let a=-12;a<=12;a++)for(let b=-12;b<=12;b++){
  if(a*b===0)continue;
  // 1 and a*z+b*z^2: four projective samples yield rank 4 unless their image points are concyclic.
  const P=phases.map(z=>[[1,0],add(mul([a,0],z),mul([b,0],mul(z,z)))]);
  const actual=det(P.map(H));
  assert(actual===16*a**2*b**2);generic++;
  // Basis mixing [[a, i b],[1, a+b i]] is invertible.
  const A=[a,0],B=[0,b],C=[1,0],D=[a,b];
  assert(!zero(add(mul(A,D),neg(mul(B,C)))));
  function basis([u,v]){return [dot([A,B],[u,v]),dot([C,D],[u,v])]}
  assert(det(P.map(basis).map(H))!==0);
  const Q=phases.map(z=>[[1,0],z]);
  assert(det(Q.map(basis).map(H))===0);
  mixed+=2;
  // Equal coefficient evaluations on unit circle include the complete circular family.
  // Verify simultaneous basis change of mode vectors and transpose-change of edges.
  for(const v of Q){
    const edge=[[a-b,2],[3,-a]];
    const newEdge=[dot(edge,[A,C]),dot(edge,[B,D])];
    assert(String(dot(edge,basis(v)))===String(dot(newEdge,v)));
    projections++;
  }
}
console.log({generic,mixed,projections});
