/* Exact checks of the second-displacement algebra and the good-prime counts. The nonsquare scan is a cross-check; the descent in the proof is unbounded. */
const gcd=(a,b)=>b?gcd(b,a%b):a;
function isq(x){if(x<2n)return true;if(![0n,1n,4n,9n].includes(x%16n))return false;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y*y===x;y=z;}}
function run(N){
let ratios=0,modExcluded=0,squares=[];
for(let u=3;u<=N;u+=2)for(let v=1;v<u;v+=2)if(gcd(u,v)===1){
 ratios++;
 if(u*v%3===0||u*v%5===0)modExcluded++;
 const a=BigInt(u)**8n,b=BigInt(v)**8n,S=a+b,D=a-b;
 if(isq(4n*S*S+D*D))squares.push([u,v]);
}
return {ratios,modExcluded,squares};}
function points(p){let n=1;for(let x=0;x<p;x++)for(let y=0;y<p;y++)if((y*y-x*x*x-6*x*x-25*x)%p===0)n++;return n;}
function checkQuadratics(){
 let checks=0;
 for(let u=2n;u<=9n;u++)for(let v=1n;v<u;v++)for(let B=1n;B<=9n;B++)for(let U=1n;U<=15n;U++)for(let z=1n;z<=15n;z++){
  const D=u**8n-v**8n,S=u**8n+v**8n,Q=u**16n+u**8n*v**8n+v**16n;
  const C=z*(3n*U*U+3n*z*U+z*z)-B*B*(D*U-v**8n*z);
  const W=6n*z*U+3n*z*z-D*B*B,A=D*D*B*B-3n*S*z*z,k=A-D*W;
  if(k*(2n*A-k)!==12n*z*(Q*z**3n-C*D*D))throw Error("second displacement identity");
  checks++;
 }
 return checks;
}
console.log({ratios:run(999),goodPrimes:[3,7,11].map(points),algebraChecks:checkQuadratics()});