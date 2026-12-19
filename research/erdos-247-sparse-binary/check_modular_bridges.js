// Exact finite test of the bridge and residue containment used in the note.
// For huge moduli this checks the bridge points directly, not by sampling.
// The theorem's asymptotic counting and positivity are proved in the note.

const H = j => 1n << BigInt(j**3);
const M = j => j === 1 ? 1n : H(j) << BigInt(j);
function bridge(j) {
  const h=H(j), end=BigInt(j)*M(j), block=M(j-1), J=BigInt(j);
  const out=[h];
  while(out.at(-1)<end) {
    const a=out.at(-1);
    const b=((J+1n)*a + J*block - 1n)/(J*block)*block;
    const c=b<end?b:end;
    if(!(c>a && c*J <= (J+2n)*a)) throw Error('gap');
    out.push(c);
  }
  return out;
}
const bridges = new Map(Array.from({length:15},(_,i)=>[i+2,bridge(i+2)]));
for(const [j,b] of bridges) {
  for(const [i,arr] of bridges) {
    for(const x of arr) {
      if(i!==j && x%M(j)>=H(j)) throw Error('foreign bridge');
      if(i>j && x%M(j)!==0n) throw Error('late bridge');
    }
  }
  if(b.length>3*j*j) throw Error('count');
}
const bigint=bridges.get(16).at(-1);
const basisSmall = n => {
  const b=BigInt(n);
  return [...bridges].every(([j])=>b%M(j)<H(j));
};
const limit=4096;
const pts=new Set(Array.from({length:limit},(_,i)=>i+1).filter(basisSmall));
for(const b of bridges.get(2)) if(b<=BigInt(limit))pts.add(Number(b));
const mod=1024, range=256, ext=[...bridges.get(2)].map(x=>Number(x%1024n));
for(let d=1,S=new Set([0]);d<=3;d++){
  const T=new Set();
  for(const x of S)for(const a of pts)T.add((x+a)%mod);
  S=T;
  let centers=new Set([0]);
  for(let k=0;k<d;k++){
    const next=new Set();
    for(const a of centers)for(const b of [0,...ext])next.add((a+b)%mod);
    centers=next;
  }
  const covered=new Set();
  for(const c of centers)for(let t=-12;t<d*range;t++)covered.add((c+t+mod)%mod);
  for(const x of S) for(let shift=0;shift<=12;shift++)
    if(!covered.has((x-shift+mod)%mod))throw Error('carry neighborhood');
  console.log('d',d,'finite residues',S.size,'cover',covered.size);
}
console.log('bridge sizes j=2..16',[...bridges.values()].map(b=>b.length));
console.log('largest endpoint bit length',bigint.toString(2).length);
