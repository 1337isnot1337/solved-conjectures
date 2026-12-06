// Exact finite checks of the normalized mixed-difference congruence.
const val=(n,p)=>{let k=0;while(n%p===0n){k++;n/=p;}return k;};
let n=0;
for(const p of [2n,3n,5n,7n,11n,13n])for(let g=1n;g<=3n;g++){
 if(p===2n&&g<2n)continue;
 const modulus=p**(p===2n?g-1n:g);
 for(let e=2n;e<=18n;e++)for(let a=1n;a<=9n;a++)if(a%p!==0n)
 for(let i=1n;i<=6n;i++)for(let j=1n;j<=6n;j++){
  const h=p**g*i,l=p**g*j,m=(a+h+l)**e-(a+h)**e-(a+l)**e+a**e;
  const lead=e*(e-1n)*a**(e-2n)*h*l;
  if((m-lead)%(p**BigInt(val(lead,p))*modulus)!==0n)throw Error("mixed difference");
  const d=a+h+l,power=p**BigInt(g===1n?2:4)*j;
  const f=d**e-(d-power)**e,L=e*d**(e-1n)*power;
  if((f-L)%(p**BigInt(val(L,p))*modulus)!==0n)throw Error("first difference");
  n++;
 }
}
console.log({checks:n});
