// Small grouped-template constructions checked by exact generalized CRT.
const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
const norm=(a,m)=>(a%m+m)%m;
function crt(a,m,b,n){
 let x=1n,y=0n,r=m,s=n;
 while(s){const q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y]}
 if((b-a)%r!==0n)return null;
 const nm=(m/r)*n;
 return [norm(a+m*norm(((b-a)/r)*x,n/r),nm),nm];
}
const primes=[];for(let p=2;p<=500;p++)if(!primes.some(q=>q*q<=p&&p%q===0))primes.push(p);
function run(k,G,P){
 const pp=primes.filter(p=>p<=P);
 let C=1n;for(const p of pp)C*=BigInt(p)**BigInt(Math.ceil(k/(p-1)));
 const residues=[];
 for(let i=0;i<k;i++){let r=0n,m=1n;for(const p of pp){
  const j=Math.floor(i/(p-1)),d=i%(p-1)+1;
  [r,m]=crt(r,m,BigInt(d)*BigInt(p)**BigInt(j),BigInt(p)**BigInt(j+1));
 }residues.push(r)}
 const T0=1000000n*BigInt(k),S0=C*C*10n**12n,S=S0*T0;
 let rng=(98192743291n+BigInt(k))|1n;
 const mask=(1n<<64n)-1n;
 function rand(){let z=0n;for(let i=0;i<C.toString(2).length+60;i+=64){
  rng^=(rng<<13n)&mask;rng^=rng>>7n;rng^=(rng<<17n)&mask;z=(z<<64n)|rng;
 }return z}
 for(let trial=1;trial<=300;trial++){
  const h=[],sz=k/G;
  for(let i=0;i<k;i++){
   const v=T0*BigInt(Math.floor(i/sz))+BigInt(i%sz);
   const base=S0*(v+1n),r=base+norm(residues[i]-base,C);
   h.push(r+C*(rand()%(S0/(200n*C))));
  }
  let q=[0n,1n];
  for(let i=0;i<k&&q;i++)for(let j=i+1;j<k&&q;j++)q=crt(q[0],q[1],-h[i],h[j]-h[i]);
  if(!q)continue;
  const shift=q[0]||q[1],a=h.map(x=>x+shift);
  let edges=0,D=1n;
  for(let i=0;i<k;i++){D=D/gcd(D,a[i])*a[i];for(let j=i+1;j<k;j++){
   const d=a[j]-a[i],g=Math.floor(j/sz)-Math.floor(i/sz);
   if(d<=0n||a[i]%d||a[j]%d)throw Error("divisibility");
   if(g>0&&10000n*gcd(d-BigInt(g)*S,0n)>=S)throw Error("geometry");
   edges++;
  }}
  return {k,G,P,trial,edges,heightBits:a.at(-1).toString(2).length,lcmBits:D.toString(2).length};
 }
 throw Error("none");
}
for(const row of [[4,2,11],[6,3,23],[8,4,53],[12,3,137],[16,4,307]])console.log(run(...row));
