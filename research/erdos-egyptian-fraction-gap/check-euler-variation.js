// Exact rational checks of the local identities. Not an analytic simulation.
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
function f(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];}
const add=(x,y)=>f(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>f(x[0]*y[0],x[1]*y[1]),div=(x,y)=>f(x[0]*y[1],x[1]*y[0]),abs=a=>a[0]<0n?neg(a):a;
const le=(x,y)=>x[0]*y[1]<=y[0]*x[1],eq=(x,y)=>le(x,y)&&le(y,x);
const pow=(a,n)=>Array.from({length:n}).reduce(z=>mul(z,a),f(1));
let seed=1299827;const draw=()=>f(((((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>16)%31)-15),15);
const one=f(1);
let normalization=0,derivatives=0;
for(let k=2;k<=24;k++)for(const p of [211,223,227,229,233,239]) {
 if(p<8*k+8)continue;
 const mass=div(sub(one,f(k,p)),pow(sub(one,f(1,p)),k));
 const prime=div(sub(one,f(k-1,p-1)),pow(sub(one,f(1,p)),k-1));
 if(!eq(mass,prime))throw Error('normalization');
 normalization++;
 for(const [r,b] of [[k,p],[k-1,p-1]])for(let trial=0;trial<5;trial++){
  const xs=Array.from({length:r},draw),ys=Array.from({length:r},draw);
  const s=xs.reduce((z,x,i)=>add(z,sub(add(x,ys[i]),mul(x,ys[i]))),f(0));
  for(let j=0;j<r;j++){
   const x=xs[j],y=ys[j];
   const d=add(div(sub(y,one),sub(f(b),s)),sub(div(one,sub(f(p),x)),div(y,sub(f(p),mul(x,y)))));
   if(!le(abs(d),mul(abs(sub(one,y)),f(20*k,p*p))))throw Error('derivative');
   derivatives++;
  }
 }
}
console.log({normalization,derivatives});
