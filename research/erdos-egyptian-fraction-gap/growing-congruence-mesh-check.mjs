// Exact unit correction count and robustness checks. Run with Node.js.
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function run(R){
const unit=Array.from({length:R},(_,r)=>gcd(r,R)===1);
const ps=[];for(let p=2,n=R;p<=n;p++)if(n%p===0){ps.push(p);while(n%p===0)n/=p}
const U=unit.reduce((s,u)=>s+ +u,0);
let exact=0,min=R;
for(let c=0;c<R;c++){
 let cnt=0;for(let u=0;u<R;u++)if(unit[u]&&unit[(c-u+R)%R])cnt++;
 let pred=R;for(const p of ps)pred=pred/p*(c%p===0?p-1:p-2);
 if(cnt!==pred)throw Error("local count");
 if(cnt)min=Math.min(min,cnt);
 exact++;
}
const misses=Math.min(Math.floor((min-1)/2),U);
const keep=unit.slice();let removed=0;for(let u=0;u<R&&removed<misses;u++) if(keep[u]&&((u*73+19)%101)<60){keep[u]=false;removed++}
const odd=keep.findIndex(Boolean);
for(let c=0;c<R;c++){
 const useOdd=(R%2===0&&c%2===1);
 const a=(c-(useOdd?odd:0)+R)%R;let u=0;
 for(;u<R;u++)if(keep[u]&&keep[(a-u+R)%R])break;
 if(u===R)throw Error("pair/triple fails");
}
return {R,U,min,removed,exact};
}
for(const R of [81,256,540,1155,2520,7200])console.log(run(R));
