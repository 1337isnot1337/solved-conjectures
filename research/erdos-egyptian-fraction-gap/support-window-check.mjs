// Exact witness search for a finite relaxation of Erdős #287.
// Run with Node.js. The largest arrays have 10,000,001 32-bit entries.
function build(B,N) {
const gcd=(a,b)=>b?gcd(b,a%b):a;
const Ds=[1];let D=1;for(let j=1;j<=B;j++){D=D/gcd(D,j)*j;Ds.push(D)}
const full=Array.from({length:B+1},(_,i)=>i?D/i:0).reduce((a,b)=>a+b,0);
const spf=new Uint32Array(Math.max(full,N)+1);
for(let p=2;p<spf.length;p++)if(!spf[p]){
 spf[p]=p;
 if(p*p<spf.length)for(let k=p*p;k<spf.length;k+=p)if(!spf[k])spf[k]=p;
}
const hit=new Map();
const save=(p,c,mask)=>{
 if(!hit.has(p))hit.set(p,{earliest:c,which:new Uint8Array(B+1).fill(B+1)});
 const h=hit.get(p);h.earliest=Math.min(h.earliest,c);
 for(let u=1;u<=c;u++)if(mask&(1<<(u-1)))h.which[u]=Math.min(h.which[u],c);
};
for(let mask=1;mask<1<<B;mask++){
 let d=0,c=0;for(let u=1;u<=B;u++)if(mask&(1<<(u-1))){d+=D/u;c=u}
 for(let n=d;n>1;){let p=spf[n];if(p>B)save(p,c,mask);while(n%p===0)n/=p}
}
for(let p=2;p<=B;p++)if(spf[p]===p){
 const b=p-1;
 const inv=[0];for(let u=1;u<=b;u++){let v=1;while(u*v%p!==1)v++;inv[u]=v}
 for(let mask=1;mask<1<<b;mask++){
  let sum=0,c=0;for(let u=1;u<=b;u++)if(mask&(1<<(u-1))){sum+=inv[u];c=u}
  if(sum%p===0)save(p,c,mask);
 }
}
const windows={};
for(const mode of ["sophie","numerator","allOrNothing","support","powers"]){
 const upper=new Uint32Array(N+1);
 for(let p=2;p<=N;p++)if(spf[p]===p)for(let h=p;h<=N;h*=p){
  const limit=Math.min(mode==="sophie"?2:B,p-1,Math.floor(N/h));
  let sum=0;
  for(let u=1;u<=limit;u++){
   let c;
   if(mode==="sophie")c=limit+1;
   else if(mode==="numerator"){c=u;sum=0;while(c<=limit){sum=0;for(let j=1;j<=c;j++)sum+=Ds[c]/j;if(sum>=p)break;c++}}
   else c=mode==="allOrNothing"?(hit.get(p)?.earliest??B+1):(hit.get(p)?.which[u]??B+1);
   if(c<=u)continue;
   const end=Math.min(N,h*Math.min(c,limit+1)-1);
   upper[h*u]=Math.max(upper[h*u],end);
  }
  if(mode!=="powers")break;
 }
 const out=new Uint32Array(N+1);
 let edges=0;
 for(let k=2;k<N;k++) {
  if(mode==="sophie"&&!(spf[k]===k&&k>=5&&k%2===1&&k+1>=6&&spf[(k+1)/2]===(k+1)/2&&((k+1)/2)>3 ||
    spf[k+1]===k+1&&k+1>=5&&k%2===0&&k>=6&&spf[k/2]===k/2&&k/2>3))continue;
  const u=Math.min(upper[k],upper[k+1],Math.floor(163*(k+1)/60));
  if(u>=k+1){out[k+1]=u;edges++;}
 }
 let max=0,count=0,holes=[],lastHole=0;
 for(let m=2;m<=N;m++){max=Math.max(max,out[m]);if(max>=m)count++;else{lastHole=m;if(holes.length<60)holes.push(m)}}
 let left=2,best=0,start=2,ladder=[],witness;
 while(left<=N){
  for(;start<=left;start++)if(out[start]>best){best=out[start];witness=start-1;}
  if(best<left){left++;continue;}
  ladder.push([left,best,witness]);left=best+1;
 }
 windows[mode]={edges,count,holes,lastHole,intervals:ladder.length,ladder};
}
return windows;
}
function checkLadder(rows,B,N) {
  const gcd=(x,y)=>y?gcd(y,x%y):x;
  function absent(n,M,mode){
    for(let p=2;p<=n;p++){
      if(n%p!==0)continue;
      let prime=true;for(let d=2;d*d<=p;d++)if(p%d===0){prime=false;break}
      if(!prime)continue;
      let h=p;while(n/h%p===0)h*=p;
      if(mode!=="powers"&&h!==p)continue;
      const b=Math.floor(M/h),u=n/h;
      if(b>=p||b>(mode==="sophie"?2:B))continue;
      let D=1;for(let j=1;j<=b;j++)D=D/gcd(D,j)*j;
      let feasible=false;for(let mask=1;mask<1<<b;mask++){
        if((mode==="support"||mode==="powers")&&!(mask&(1<<(u-1))))continue;
        let num=0;for(let j=1;j<=b;j++)if(mask&(1<<(j-1)))num+=D/j;
        if(num%p===0){feasible=true;break;}
      }
      if(!feasible)return true;
    }
    return false;
  }
  let total=0;
  for(const [mode,x] of Object.entries(rows)){
    let prev=1,count=0;
    for(const [l,r,k] of x.ladder){
      if(l<=prev||r>N||r<l||l<=k||60*r>163*(k+1)||!absent(k,r,mode)||!absent(k+1,r,mode))throw Error(JSON.stringify({mode,l,r,k}));
      prev=r;count+=r-l+1;total++;
    }
    if(count!==x.count)throw Error("coverage mismatch");
  }
  return total;
}
const B=12,N=10000000,rows=build(B,N);
const expected={sophie:[61392,9999983,36],numerator:[430408,9999984,18],allOrNothing:[439516,9999986,17],support:[439668,9999986,17],powers:[440861,9999998,19]};
for(const [mode,row] of Object.entries(rows)){
 if(JSON.stringify([row.edges,row.count,row.intervals])!==JSON.stringify(expected[mode]))throw Error(mode);
}
console.log({verifiedRungs:checkLadder(rows,B,N),rows});
