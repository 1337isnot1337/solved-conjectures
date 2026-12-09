// Certify smooth reduction at one split prime for each sample curve.
const gcd=(a,b)=>b?gcd(b,a%b):a;
const pow=(a,n,p)=>{let r=1;for(;n;n>>=1,a=a*a%p)if(n&1)r=r*a%p;return r;};
const primes=[];for(let p=2;p<=3000;p++)if(!primes.some(q=>q*q<=p&&p%q===0))primes.push(p);
let pairs=0,maxPrime=0;
for(let e=3;e<=13;e++)for(let m=2;m<=24;m++)for(let n=1;n<m;n++)if(gcd(m,n)===1){
 const p=primes.find(p=>{
  if((p-1)%(e-1)||e*m*n%p===0)return false;
  const residues=[];
  for(let z=2;z<p;z++)if(pow(z,e-1,p)===1)residues.push(pow(pow(z-1,e-1,p),p-2,p));
  if(residues.length!==e-2)throw Error("missing critical point");
  const scale=pow(2*m,e,p),other=pow(2*n,e,p);
  const left=new Set(residues.map(r=>scale*r%p));
  return residues.every(s=>!left.has(other*s%p));
 });
 if(!p)throw Error([e,m,n].join(","));
 maxPrime=Math.max(maxPrime,p);pairs++;
}
console.log({pairs,maxPrime});
