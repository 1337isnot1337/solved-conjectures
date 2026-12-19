// Erdős dot 2, #145. Exact exponent checks for the strongly clustered quartic.
const Q=1000000000n,h=177500000n,v=Q-h,mu=50000n,
 z0=177450000n,z1=205500000n,p=264500000n,B=270000000n,C=140000000n;
const max=(...a)=>a.reduce((x,y)=>x>y?x:y), min=(...a)=>a.reduce((x,y)=>x<y?x:y);
const margins=[],radiusSlacks=[];
for(const z of [z0,z1]){
 const sigma=6n*(z+mu)-v,g=5n*(z+mu)-v;
 if(sigma<=0n||sigma>=v||g<=0n)throw Error("scale existence");
 for(const s of [0n,sigma]){
   const r30=max(0n,10n*s,6n*(s+g),30n*(s-B),15n*(s-C));
   let loss30=0n;
   for(let j=0n;j<30n;j++) loss30+=max(0n,(59n-2n*j)*r30-30n*s);
   margins.push(30n*(1770n*z-30n*Q-810n*p)-loss30);
   radiusSlacks.push(30n*(z-5n*mu)-r30);
 }
}
const other=[
 v-4n*z1,5n*z1-v,15n*z1+v-3n*Q-3n*p,
 C+z0-B,2n*z0-B,z0-C
];
if(min(...margins,...radiusSlacks,...other)<=0n)throw Error("quartic radius margin");
console.log({vertexMargins:margins.map(x=>Number(x)/Number(30n*Q)),
 minimumRadiusSlack:Number(min(...radiusSlacks))/Number(30n*Q),scalarChecks:other.length});
