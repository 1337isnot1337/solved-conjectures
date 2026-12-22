'use strict';
const A=require('node:assert/strict');
function matching(n,profiles,quotas){
 const clones=[];
 quotas.forEach((p,v)=>{for(let k=0;k<2*p;k++)clones.push(v);});
 const owner=clones.map(()=>-1);
 function augment(i,seen){
  for(let j=0;j<clones.length;j++)if((profiles[i]&(1<<clones[j]))&&!seen[j]){
   seen[j]=true;
   if(owner[j]===-1||augment(owner[j],seen)){owner[j]=i;return true;}
  }
  return false;
 }
 for(let i=0;i<profiles.length;i++)if(!augment(i,owner.map(()=>false)))return null;
 const out=profiles.map(()=>-1);
 owner.forEach((i,j)=>out[i]=clones[j]);
 return out;
}

const bit=v=>1<<v;
let seed=41631;
function pick(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;}
let audits=0,critical=0;
for(let t=4;t<=6;t++)for(let rep=0;rep<50;rep++){
 const n=2*t+1,U=(1<<n)-1,k=n-3,j=n-2,l=n-1,P=(1<<k)-1;
 const E=[],S=[],d=Array(n).fill(0),F=[],Tj=[],Tl=[],bridge=[];
 function add(x,u,p){A(x&bit(u));const i=E.length;E.push(x);S.push(p||[x,x]);d[u]++;return i;}
 for(let v=0;v<k;v++){
  const w=(v+1)%k,x=bit(v)|bit(w);
  for(let a=0;a<t;a++){
   const z=add(x,v,a===0&&w?[bit(v),bit(w)]:null);
   if(a===0&&w)F.push(z);
  }
 }
 let universal=0;
 for(let w=0;w<4;w++)for(let a=0;a<t;a++){
  const v=pick(k),u=[v,k,j,l][w],s=w===2?j:w===3?l:w===0?j:l;
  const typeA=bit(v)|bit(k)|bit(s);
  const x=universal<t-1 && pick(6)===0 ? typeA|bit(s===j?l:j) : typeA;
  universal+=Number(x!==typeA);
  const z=add(x,u);bridge.push(z);
  if(x===typeA)(s===j?Tj:Tl).push(z);
 }
 A(Tj.length>0&&Tl.length>0&&4*t+universal<=5*t-1);
 const C=[];
 for(let X=1;X<U;X++){
  const p=d.reduce((a,z,v)=>a+((X&bit(v))?z:0),0);
  const slack=E.filter(z=>z&X).length-p;
  A(slack>=t);
  if((X&~P)===bit(k))A(slack>=2*t);
  if(slack===t&&F.every(z=>Number(!!(S[z][0]&X))+Number(!!(S[z][1]&X))===1)){
   const B=X&~P; if(B===bit(j)||B===bit(l))C.push(X);
  }
 }
 critical+=C.length;
 // Exhaustively try the three slot choices, always keeping the two omission
 // types if no singleton has a zero-miss tight cut.
 let ans=null;
 for(const bj of (C.length?bridge.filter(z=>E[z]&bit(j)):Tj)){
  if(ans)break;
  for(const bl of (C.length?bridge.filter(z=>E[z]&bit(l)):Tl)){
   if(bl===bj)continue;
   for(const bk of bridge){
    if(bk===bj||bk===bl)continue;
    for(const [z,v] of [[bj,j],[bl,l],[bk,k]])S[z]=[E[z]&P,bit(v)];
    ans=matching(n,S.flat(),d);
    if(ans)break;
    for(const z of [bj,bl,bk])S[z]=[E[z],E[z]];
   }
   if(ans)break;
  }
 }
 A(ans);
 const parents=Array.from({length:n},(_,v)=>v);
 function root(v){while(parents[v]!==v)v=parents[v];return v;}
 for(let z=0;z<E.length;z++)parents[root(ans[2*z])]=root(ans[2*z+1]);
 A(parents.every((_,v)=>root(v)===root(0)));audits++;
}
console.log('Five-reserve full-width cases: '+audits+' exact four-part low-excess slot models; '+critical+' active singleton-family observations; literal Hall and connected matchings passed.');

// The published low-excess package now has both the five-reserve theorem for
// small reserves and its six-reserve strengthening. Keep the package entry
// point used by the repository's scoped verifier; run each extension in full.
for (const file of [
 'check_six_reserve_full_closure.js',
 'check_six_reserve_packing.js',
 'check_four_singleton_closure.js',
 'check_five_two_singleton_closure.js',
 'check_six_reserve_singleton_boundary.js',
 'check_five_one_singleton.js',
]) require('./' + file);

// Endpoint transfers in the same Chvátal package; keep the repository-wide
// step declaration unchanged and exercise the additions from its entry point.
require('./check_mixed_clique_separator_shores.js');
require('./check_fractional_prescribed_paths.js');

require("./check_recursive_clique_separator_shores.js");

require("./check_leaf_sponsored_nonclique.js");

require("./check_laminar_two_factor_transfer.js");

require("./check_bypass_reserve_factor.js");

require("./check_triangle_free_factor_charges.js");

require("./check_alternating_factor_quotients.js");

require("./check_square_splice_obstruction.js");

require("./check_private_cycle_bypass.js");

require("./check_independent_fibre_hamilton.js");

require("./check_simplicial_singleton_lifts.js");

require("./check_paired_fibre_linkage.js");

require("./check_fibre_connectivity_retention.js");

require("./check_mixed_module_toughness.js");

require("./check_exceptional_wide_core.js");
require("./check_distributed_path_absorption.js");

require("./check_oriented_blue_capacity.js");

require("./check_saturated_interface_repair.js");
require("./check_scarce_interface_reservation.js");
require("./check_undirected_saturated_repair.js");
