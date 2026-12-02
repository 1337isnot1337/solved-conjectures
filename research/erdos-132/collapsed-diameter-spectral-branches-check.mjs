import assert from "node:assert/strict";
// Erdős #132: exact real-rational spectral branch slice of the collapsed-diameter classifier.
// Unit-disc orbit represented by reduced signed numerator and positive denominator.
const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
const R=[];
for(let n=1;n<=11;n++)for(let a=1-n;a<n;a++)if(gcd(a,n)===1)R.push([a,n]);
const mul=([a,b],[c,d])=>[a*c,a*d+b*c,b*d];
const norm=([a,b,c])=>[a*a+b*b+c*c,b*(a+c),a*c].join(",");
const nonprop=([a,b,c],[d,e,f])=>a*e!==b*d||a*f!==c*d||b*f!==c*e;
const at=([a,b,c],[x,y])=>a*y*y+b*x*y+c*x*x;
const proj=(p,q)=>[at(p,q),at([...p].reverse(),q)];
let comparisons=0, coincident=0, sharedOrbit=0, disjointOrbit=0, bisectors=0;
for(let i=0;i<R.length;i++)for(let j=i;j<R.length;j++){
 const [a,b]=R[i],[c,d]=R[j];
 const F=Array.from({length:4},(_,k)=>mul(k&1?[-a,b]:[b,-a],k&2?[-c,d]:[d,-c]));
 assert(F.every(f=>norm(f)===norm(F[0])));
 for(let h=0;h<R.length;h++){
   const [x,y]=R[h],U=a*y-b*x,V=b*y-a*x,W=c*y-d*x,Z=d*y-c*x;
   const bisector=Math.abs(U*Z)===Math.abs(W*V);
   if(i!==j && h!==i && h!==j && bisector)bisectors++;
   for(let k=0;k<4;k++)for(let l=k+1;l<4;l++){
    if(!nonprop(F[k],F[l]))continue;
    const [m,n]=proj(F[k],R[h]),[o,p]=proj(F[l],R[h]);
    if((m===0 && n===0)||(o===0 && p===0))continue;
    const same=m*p===n*o; comparisons++;
    if(h!==i&&h!==j)assert(same===(k===1&&l===2&&i!==j&&bisector));
    else if(h===i&&h!==j) assert(same===((k&1)===(l&1)));
    else if(h===j&&h!==i) assert(same===((k&2)===(l&2)));
    else assert(!same);
    if(same){coincident++;if(h===i||h===j)sharedOrbit++;else disjointOrbit++;}
   }
 }
}
assert(sharedOrbit>0&&disjointOrbit>0&&bisectors>0);
let ratioChecks=0;
for(let r=1;r<=10;r++)for(let d=r+1;d<=12;d++)for(let A=1;A<=24;A++)for(let B=1;B<=24;B++){
 const U=r*r*d*d, inner=r**4, outer=d**4;
 assert((A*(inner-U)+B*(outer-U)===0)===(B*d*d===A*r*r));
 assert((A*(outer-U)+B*(inner-U)===0)===(A*d*d===B*r*r));
 ratioChecks+=2;
}
console.log({ratioChecks,orbits:R.length,comparisons,coincident,sharedOrbit,disjointOrbit,bisectors});
