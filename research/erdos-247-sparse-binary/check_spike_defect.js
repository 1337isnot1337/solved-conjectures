// Exact check of the missing-square residue on each event interval.
const mod=(a,q)=>(a%q+q)%q;
const max=(a,b)=>a>b?a:b, min=(a,b)=>a<b?a:b;
function pow(a,n,q){
  let r=1n;
  for(;n;n>>=1n,a=a*a%q) if(n&1n)r=r*a%q;
  return r;
}
const u=i=>(1n<<BigInt(i))+BigInt(i)**4n;
function amp(i){
  let m=1n;
  for(let k=1;k<=i;k+=2)m*=BigInt(k);
  return mod(pow(2n,u(i),m)*((i&1)?-1n:1n),m);
}
const amplitudes=Array.from({length:101},(_,i)=>amp(i));
let stages=0, intervals=0;
for(const q of [3n,5n,9n,15n,21n,31n,45n]){
  const first=Number(q);
  const b=amplitudes.map((a,i)=>mod(a*pow((q+1n)/2n,u(i),q),q));
  for(let i=first+16;i<=100;i++){
    const lo=max(max(2n*u(i-1),u(i)+u(first-1)),u(i));
    const hi=min(u(i+1),2n*u(i));
    if(lo>=hi)throw Error('empty core');
    const cuts=[lo,hi];
    for(let k=first;k<i;k++){
      const v=u(i)+u(k);
      if(lo<v&&v<hi)cuts.push(v);
    }
    cuts.sort((a,b)=>a<b?-1:a>b?1:0);
    for(const n of cuts.slice(0,-1)){
      let old=0n, visible=0n;
      for(let k=2;k<i;k++) {
        old=mod(old+b[k],q);
        if(u(k)+u(i)<=n) visible=mod(visible+b[k],q);
      }
      const prefix=old+b[i], square=old*old+2n*b[i]*visible;
      const defect=mod(square-prefix*prefix,q);
      if(defect!==1n&&defect!==q-1n)throw Error('missing-square parity');
      intervals++;
    }
    stages++;
  }
}
console.log(stages, 'stages and',intervals,'event intervals verified');
