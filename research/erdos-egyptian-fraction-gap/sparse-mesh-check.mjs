// Exact scaled rational experiment for sparse-mesh.md. No equation-solving claim.
function run(M,K,D){
 const a=Math.floor(M/4);
 const gg=(a,b)=>{while(b){const r=a%b;a=b;b=r}return a};
 let L=1n;for(let n=a;n<=M;n++){const b=BigInt(n);L=L/gg(L,b)*b}
 const w=n=>L/BigInt(n);
 const fixed=new Int8Array(M+1), omitted=new Uint8Array(M+1), reserved=new Uint8Array(M+1);
 for(let n=a+1;n<M;n++){if(n%1009===7){fixed[n]=-1;omitted[n]=1}else if(n%1103===11)fixed[n]=1}
 fixed[a]=fixed[M]=1;
 const frac=Math.floor((M-a)/(4*K));const gains=[];
 for(let r=1;r<=K;r++){
  const region=a+(K-r)*frac,last=region+frac;const stride=Array.isArray(D)?D[r-1]:D;const len=(2<<r)*stride;
  const gs=[];
  for(let b=region+((region-a)&1);b+len<=last;b+=len){
   let clean=true;for(let n=b-1;n<=b+len;n++)if(fixed[n]===-1||(n>=b&&n<b+len&&fixed[n]===1)){clean=false;break}
   if(!clean)continue;
   for(let n=b;n<b+len;n++)reserved[n]=1;
   for(let j=0;j<stride;j++){
    const g=[];let delta=0n;
    for(let t=0;t<1<<r;t++){
     const n=b+2*(j+stride*t);
     let odd=0;for(let k=t;k;k&=k-1)odd^=1;
     if(!odd){omitted[n]=1;delta+=w(n)}else delta-=w(n);
     g.push(n);
    }
    if(delta<=0n)throw Error("nonpositive");
    gs.push({g,delta});
   }
  }
  gains.push(gs);
 }
 const coarse=[];
 for(let n=a+1;n<M;n++)if(n%2===a%2&&!fixed[n]&&!reserved[n]&&!reserved[n-1]&&!reserved[n+1]&&fixed[n-1]!==-1&&fixed[n+1]!==-1){omitted[n]=1;coarse.push(n)}
 let sum=0n;for(let n=a;n<=M;n++)if(!omitted[n])sum+=w(n);
 if(sum>=L)return {why:"min",M,K,D};
 let old=0n;for(const n of coarse){const z=w(n);if(sum+z>L){old=z;break}sum+=z;omitted[n]=0}
 if(!old&&sum<L)return {why:"max",M,K,D};
 for(let r=0;r<K;r++){
  const gs=gains[r];if(gs.reduce((z,e)=>z+e.delta,0n)<L-sum)return {why:"width",M,K,D,r:r+1,num:gs.length};
  let mesh=0n;for(const {g,delta} of gs){if(delta>mesh)mesh=delta;if(sum+delta>L)continue;sum+=delta;for(const n of g)omitted[n]^=1;}
  if(L-sum>=mesh)throw Error("mesh");
 }
 let re=0n;for(let n=a;n<=M;n++){
  if(fixed[n]===1&&omitted[n]||fixed[n]===-1&&!omitted[n]||omitted[n]&&omitted[n-1])throw Error("status/gap");
  if(!omitted[n])re+=w(n);
 }
 if(re!==sum||sum>L)throw Error("rational sum");
 function ln(b){if(b===0n)return -Infinity;const s=b.toString();return Math.log10(Number(s.slice(0,14)))+s.length-Math.min(s.length,14)}
 return {M,K,D,groups:gains.map(a=>a.length),log10error:ln(L-sum)-ln(L)};
}
for(const args of [[5000,1,[8]],[10000,2,[16,16]],[20000,3,[24,20,16]],[30000,4,[40,24,12,6]]]){
 const r=run(...args);if(r.why)throw Error(JSON.stringify(r));console.log(r);
}