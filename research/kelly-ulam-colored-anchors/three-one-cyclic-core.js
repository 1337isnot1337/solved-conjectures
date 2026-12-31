// Exact integer finite-core checker for the (3,1) distinct-response branch.
// Run with node three-one-cyclic-core.js. No external dependencies.
"use strict";
function rank(cols) {
  const n=cols[0].length, a=Array.from({length:n},(_,i)=>cols.map(v=>BigInt(v[i])));
  let r=0;
  for(let j=0;j<cols.length;j++) {
    const k=a.findIndex((v,i)=>i>=r&&v[j]!==0n);
    if(k<0)continue;
    [a[r],a[k]]=[a[k],a[r]];
    for(let i=r+1;i<n;i++) {
      const t=a[i][j],u=a[r][j];
      for(let l=j;l<cols.length;l++)a[i][l]=u*a[i][l]-t*a[r][l];
    }
    r++;
  }
  return r;
}
const n=8, dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
const sum=v=>v.reduce((s,x)=>s+x,0);
function signedVectors(predicate) {
  const out=[];
  for(let w=0;w<3**n;w++) {
    let t=w,p=[];
    for(let i=0;i<n;i++){p.push(t%3-1);t=Math.floor(t/3);}
    if(p.filter(Boolean).length>=4&&predicate(p))out.push(p);
  }
  return out;
}
function noRepeats(cs) {
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const e=Array(n).fill(0);e[i]=1;e[j]=-1;
    if(rank([...cs,e])===3)return false;
  }
  return true;
}
function fullSupport(cs) {return !cs[0].some((_,i)=>cs.every(v=>v[i]===0));}
function exteriorSum(p,a,b) {return [a,b].every(v=>v.reduce((s,x,i)=>s+(p[i]===0?x:0),0)===0);}
function exteriorMagnitude(p,a,b) {
  const Z=p.map((x,i)=>x===0?i:-1).filter(i=>i>=0);
  if(!Z.length)return true;
  let t=Z.map(i=>a[i]);
  if(t.every(x=>x===0))t=Z.map(i=>b[i]);
  return t.every(x=>x!==0&&Math.abs(x)===Math.abs(t[0]));
}
function inc(c,k){c[k]=(c[k]||0)+1;}
function singleEight() {
  const c={},survivors=[];
  const ps=signedVectors(p=>sum(p.filter((_,i)=>i%2===0))===0&&sum(p.filter((_,i)=>i%2===1))===0);
  for(let mask=0;mask<16;mask++) {
    const bit=Array.from({length:4},(_,i)=>(mask>>i)&1);
    if(bit[0]===bit[2])continue; // otherwise the first and third frequency eigenvalues agree
    const H=p=>p.map((_,i)=>bit[0]*(p[(i+1)%8]+p[(i+7)%8])+bit[1]*(p[(i+2)%8]+p[(i+6)%8])+bit[2]*(p[(i+3)%8]+p[(i+5)%8])+bit[3]*p[(i+4)%8]);
    for(const p of ps) {
      const a=H(p),b=H(a),cs=[p,a,b];
      if(rank(cs)!==3||rank([...cs,H(b)])!==3)continue;inc(c,"rank");
      if(!fullSupport(cs))continue;inc(c,"full");
      if(!noRepeats(cs))continue;inc(c,"distinct");
      if(!exteriorSum(p,a,b))continue;inc(c,"exteriorSum");
      if(!exteriorMagnitude(p,a,b))continue;inc(c,"exteriorMagnitude");
      survivors.push({mask,p});
    }
  }
  return {signedPatterns:ps.length,counts:c,survivors};
}
function doubleFour() {
  const c={},survivors=[];
  const ps=signedVectors(p=>sum(p.slice(0,4))===0&&sum(p.slice(4))===0);
  const next=i=>Math.floor(i/4)*4+(i+1)%4,prev=i=>Math.floor(i/4)*4+(i+3)%4;
  const opposite=i=>Math.floor(i/4)*4+(i+2)%4;
  const sym=v=>v.map((_,i)=>v[next(i)]+v[prev(i)]),skew=v=>v.map((_,i)=>v[next(i)]-v[prev(i)]);
  for(let mask=0;mask<256;mask++){
    const bit=Array.from({length:8},(_,i)=>(mask>>i)&1);
    const Hmat=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>{
      if(i===j)return 0;
      const c=Math.floor(i/4),d=Math.floor(j/4);
      if(c===d)return bit[2*c+((i-j+4)%4===2?1:0)];
      return bit[4+((c===0?j-i:i-j)+8)%4];
    }));
    const H=p=>Hmat.map(row=>dot(row,p));
    for(const p of ps){
      const a=H(p),b=H(a),cs=[p,a,b];
      if(rank(cs)!==3||rank([...cs,H(b)])!==3)continue;inc(c,"rank");
      if(cs.some(v=>sum(v.slice(0,4))||sum(v.slice(4))))continue;inc(c,"cycleBalance");
      if(!fullSupport(cs))continue;inc(c,"full");
      if(cs.some(v=>rank([...cs,sym(v)])!==3)||cs.some(v=>cs.some(w=>dot(v,skew(w))!==0)))continue;inc(c,"spectral");
      if(!noRepeats(cs))continue;inc(c,"distinct");
      if(!exteriorSum(p,a,b))continue;inc(c,"exteriorSum");
      if(!exteriorMagnitude(p,a,b))continue;inc(c,"exteriorMagnitude");
      // Twice the orthogonal projection onto the two four-cycles' nonreal planes.
      // Q P Q=P^T forces its negative subspace to have half of their dimension, i.e. 2.
      if(rank(cs.map(v=>v.map((x,i)=>x-v[opposite(i)])))!==2)continue;inc(c,"nonrealHalfDimension");
      survivors.push({mask,p});
    }
  }
  return {signedPatterns:ps.length,counts:c,survivors};
}
const result={singleEight:singleEight(),doubleFour:doubleFour()};
if(result.singleEight.survivors.length||result.doubleFour.survivors.length)throw Error("Unexcluded local core");
console.log(JSON.stringify(result));
