// Erdős #287: verify primitive CRT affine templates. Node.js, no dependencies.
const mod=(x,m)=>(x%m+m)%m;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function inverse(a,m){let b=m,s=1n,t=0n;while(b){const q=a/b;[a,b]=[b,a-q*b];[s,t]=[t,s-q*t];}if(a!==1n)throw Error('not coprime');return mod(s,m);}
function crt(pairs){let x=0n,n=1n;for(const [r,m] of pairs){x+=n*mod((r-x)*inverse(n,m),m);n*=m;}return [x,n];}
function factors(a){const out=[];for(let p=2n;p*p<=a;p+=(p===2n?1n:2n)){if(a%p)continue;let f=1n;while(a%p===0n){a/=p;f*=p;}out.push([p,f]);}if(a>1n)out.push([a,a]);return out;}
function must(v){if(!v)throw Error('failed invariant');}
let seed=271828183;function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
let edgesChecked=0,rootChecks=0,calls=0,nonedgesUnrealized=0;
for(const [k,G,d0] of [[4,2,1],[6,3,1],[8,4,2]]){
 const P=[2n,3n,5n,7n,11n,13n,17n,19n].filter(p=>p<=BigInt(k));
 const small=P.map(p=>[p,p**BigInt(Math.ceil(k/Number(p-1n)))]);
 const [,Q0]=crt(small.map(([,q])=>[0n,q]));
 const edges=[],rest=[];
 for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){
   const d=Math.floor(j/(k/G))-Math.floor(i/(k/G));
   (d>=d0&&d<=G-d0?edges:rest).push([i,j]);
 }
 const S=Q0*2000000n; let accepted=0;
 for(let tt=0;tt<150&&accepted<8;tt++){
   calls++;
   const h=Array.from({length:k},(_,i)=>{
     const [r]=crt(small.map(([p,q])=>{const e=BigInt(Math.floor(i/Number(p-1n)));return [p**e*(1n+BigInt(i)% (p-1n)),q];}));
     return (BigInt(Math.floor(i/(k/G)))+1n)*S + Q0*BigInt(5*i+(rand()>>>22)%41)+r;
   });
   // Factoring after removing the known small-prime parts keeps toy runs fast.
   const bigintEdges=new Map();
   for(const [i,j] of edges){
     let f=h[j]-h[i];
     for(const p of P)while(f%p===0n)f/=p;
     for(const [p,factor] of factors(f)){if(!bigintEdges.has(p))bigintEdges.set(p,[]);bigintEdges.get(p).push([factor,i,j]);}
   }
   const congruences=small.map(([,m])=>[0n,m]);
   let ok=true;
   for(const [p,es] of bigintEdges){
     es.sort((a,b)=>a[0]>b[0]?-1:a[0]<b[0]?1:0);
     const [power,i]=es[0],r=mod(-h[i],power);
     if(es.some(([f,j])=>(r+h[j])%f!==0n)){ok=false;break;}
     let t=0n;while(h.some(a=>(a+r+t*power)%(p*power)===0n))t++;
     must(t<p);congruences.push([r+t*power,p*power]);
   }
   if(!ok)continue;
   const [u,A]=crt(congruences),a=h.map(x=>x+u),c=a.map(x=>gcd(A,x));
   for(let i=0;i<k;i++){
     let b=Q0;for(let j=0;j<k;j++)if(j!==i)b*=h[j]-h[i];
     must(b%c[i]===0n);
     must(gcd(A/c[i],a[i]/c[i])===1n);
     for(const [p] of small){must(A/c[i]%p===0n&&a[i]/c[i]%p!==0n);rootChecks++;}
     for(const p of bigintEdges.keys()){must(A/c[i]%p===0n&&a[i]/c[i]%p!==0n);rootChecks++;}
   }
   for(const [i,j] of edges){
     const d=h[j]-h[i],g=BigInt(Math.floor(j/(k/G))-Math.floor(i/(k/G)));
     must(10000n*(d-g*S)<S&&10000n*(d-g*S)>-S);
     must(A%d===0n&&c[i]%d===0n&&c[j]%d===0n);
     for(const n of [0n,5n,177n]){
       const f_i=(A/c[i])*n+a[i]/c[i],f_j=(A/c[j])*n+a[j]/c[j];
       must((c[j]/d)*f_j-(c[i]/d)*f_i===1n);
     }
     edgesChecked++;
   }
   for(const [i,j] of rest)if(c[i]%(h[j]-h[i])!==0n)nonedgesUnrealized++;
   accepted++;
 }
 must(accepted===8);
}
console.log({calls,edgesChecked,rootChecks,nonedgesUnrealized});
