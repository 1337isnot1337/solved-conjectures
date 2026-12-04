// Exact arithmetic and clipped subset-sum replay for the abstract obstruction.
// This is not a test of the Erdős conjecture for any mixed-power family.
import assert from "node:assert/strict";
function stage(y, next, d) {
  const h=9n*y/10n;
  let yp=d;
  while(yp<32n*y)yp*=d;
  const H=9n*yp/10n;
  const T=H-h-y, B=6n*y/5n;
  assert(y>h && yp>=32n*y && yp<96n*y);
  let k=10n;
  for(;k<=100n;k++){
    const lower=k*y+k*(k+1n)/2n;
    const upper=k*B-k*(k-1n)/2n;
    if(lower<=T&&T<=upper)break;
  }
  assert(k<=100n);
  const fills=Array.from({length:Number(k)},(_,i)=>y+BigInt(i+1));
  let more=T-fills.reduce((a,b)=>a+b,0n);
  for(let j=fills.length-1;j>=0;j--){
    const room=(j+1===fills.length?B:fills[j+1]-1n)-fills[j];
    const add=more<room?more:room;
    fills[j]+=add;more-=add;
  }
  assert(more===0n);
  assert(y< fills[0] && fills.at(-1)<=B && B<H-h);
  assert(fills.every((v,i)=>i===0||fills[i-1]<v));
  assert(fills.reduce((a,b)=>a+b,0n)===T);
  const a=H-h;
  let total=2n*h, remaining=total-next;
  assert(128n*total>=129n*y);
  total+=y;
  for(const coin of [...fills,a]){
    assert(128n*remaining>=129n*coin);
    assert(128n*total>=129n*coin);
    total+=coin;remaining+=coin;
  }
  assert(total===2n*H);
  return {yp,H,a,coins:[y,...fills,a],resMass:next+y};
}
let y=65536n, h=9n*y/10n, removed=0n, d=3n;
const init=[3n,h-2n,h-1n];
let first, firstFinal,y2;
for(let j=0;j<20;j++){
  assert(31n*removed<=y);
  const s=stage(y,removed,d);
  if(j===0){first=s;firstFinal=s.H;y2=s.yp;}
  assert(s.coins[0]>h);
  y=s.yp;h=s.H;removed=s.resMass;d=5n-d;
}
// Replay all assignments via a dense bitset (truncated at the first new hole).
const h0=9n*65536n/10n, cap=firstFinal;
const mask=(1n<<(cap+1n))-1n;
let bits=1n;
for(const a of [...init,...first.coins])bits=(bits|(bits<<a))&mask;
assert((bits>>h0&1n)===0n && (bits>>firstFinal&1n)===0n);
console.log({stages:20,firstHole:String(h0),nextHole:String(firstFinal),firstReservePair:["65536",String(y2)],bitsetCap:String(cap)});
