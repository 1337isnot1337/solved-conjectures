// Erdős dot 2: exact four-point denominator diagnostics (not an order screen).
const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
function isqrt(n){
  // All inputs here are small safe integers. Certify sqrt with integer products.
  let x=Math.floor(Math.sqrt(n));
  while(x*x>n)x--;
  while((x+1)**2<=n)x++;
  return x;
}
let rational=0,irrational=0,fractional=0,first=0,tight=0;
for(let a=1;a<=20;a++){
  const L=[];
  for(let s=1;s<=24;s++)for(let U=-44;U<=44;U++){
    const N=4*a*s-U*U,v=s+a-U;
    if(N>=0&&v>0)L.push({s,U,N,v});
  }
  for(let i=0;i<L.length;i++)for(let j=0;j<=i;j++){
    const x=L[i],y=L[j],P=x.N*y.N,root=isqrt(P);
    if(root*root!==P){
      // Roots are conjugate and both nonnegative (Gram/Cauchy).
      const s=2*a*(x.s+y.s)-x.U*y.U;
      if(s<0||s*s<P)throw Error('irrational conjugate');
      irrational++;continue;
    }
    for(const sign of [-1,1]){
      const bil=x.U*y.U+sign*root;
      if(bil%2!==0)throw Error('parity');
      const numerator=a*(x.s+y.s)-bil/2;
      if(numerator<0)throw Error('distance');
      const den=a/gcd(numerator,a);
      if(a%den!==0)throw Error('denominator');
      rational++;
      if(den>1){
        fractional++;
        if(numerator>a*Math.max(a,x.s,x.v,y.s,y.v)){
          first++;tight+=Number(den===a);
        }
      }
    }
  }
}
// Finite exact equality example; integer coordinates scaled by five.
const [u,v,x,y]=[[0,0],[5,10],[3,-4],[10,25]];
const d=([a,b],[c,d])=>(a-c)**2+(b-d)**2;
const sides=[d(u,v),d(u,x),d(x,v),d(u,y),d(y,v)];
if(sides.some(z=>z%25!==0||z>=d(x,y))||d(u,v)!==125||d(x,y)!==890)
  throw Error('sharp example');
if(!tight||!first||!irrational)throw Error('diagnostic coverage');
console.log({rational,irrational,fractional,first,tight});
