// Erdős #145; partial reduction only, dependent on unreviewed fixed width .1775.
"use strict";
const Q=1000000000n,N=29;
const sort=(a,b)=>a<b?-1:a>b?1:0;
function row(h,p,masks){
 const v=Q-h,b=Q-2n*p,t=p*b+100n*v,V=v*v,Z=(h-100n)*v-t;
 let rs=[],cs=[];
 for(let i=0n;i<N;i++)for(let j=0n;j<N;j++)rs.push(i*t+j*V);
 rs.sort(sort);let gain=[],c=0n;
 for(let i=0;i<N;i++){c+=rs[i];gain.push(c+BigInt(i*(i+1)/2)*Z);}
 let out=[];
 for(let [a,b0] of masks){
   cs=[];for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(i<a||j<b0)cs.push([BigInt(i)*p+BigInt(j)*b,i-2*j]);
   cs.sort((a,b)=>sort(a[0],b[0]));let C=0n,S=0,best=-Q*Q,J=0;
   for(let j=0;j<N;j++){
    C+=cs[j][0];S+=cs[j][1];
    let A=j*(j+1)/2, margin=gain[j]-v*C;
    if(j>=2&&S>=0&&27*A>101*S&&margin>best){best=margin;J=j+1;}
   }
   if(best<=0n)throw Error("mask "+[h,p,a,b0]);
   out.push({a,b:b0,used:J,margin:Number(best)/Number(Q*v)});
 }
 return out;
}


const eta=100n, slack=1000n;
const ceil=(a,b)=>(a+b-1n)/b, hi=(h,num)=>ceil(num*h,3000n)+slack;
const h0=156900000n,H1=175300000n,Hmax=177510000n;
const gamma=4015000000n,gUpper=4050000000n;
const endpoints=[
 [h0,[[7,0],[5,1],[2,2],[0,3]]],
 [158170000n,[[4,1]]],
 [161010000n,[[1,2]]],
 [162580000n,[[6,0]]],
 [165970000n,[[3,1]]],
 [169530000n,[[5,0]]],
];
const hSplit=165010000n,pCutLow=169000000n,pCutHi=171000000n;
const derivativeBound=(kn,p0,h1,tNum,tDen)=>{
 const V=Q-h1;
 // (kn/3000)*(1-4p0/Q)*V/Q + 1/8 < (tNum/tDen)*(V/Q)^2
 return 8n*3000n*tNum*V*V-8n*tDen*kn*(Q-4n*p0)*V-3000n*tDen*Q*Q;
};
const P1=hi(H1,4100n),Pmax=hi(Hmax,4100n),V1=Q-H1,Vmax=Q-Hmax;
const A=P1*(Q-2n*P1)+eta*V1;
const proof={
 overlap4015:3n*Q*Q-(8n*gamma-13n*Q)*h0,
 raw4050:2n*Q*Q-(5n*gUpper-9n*Q)*Hmax,
 crossing4050:Q*Q-gUpper*Hmax,
 upperDerivative:derivativeBound(4100n,170000000n,Hmax,3n,4n),
 upperGainDerivative:(43n-12n)*3000n-13n*4100n,
 upperP:Q-4n*Pmax,
 upperWt5:Vmax*Vmax-5n*(Q*Q/8n+eta*Vmax),
 upperWt7:7n*170000000n*(Q-340000000n)-(Q-H1)**2n,
 upperDirect:(45n*(H1-eta)+2n*V1-4n*Q-13n*P1)*V1-16n*A,
 lowerDerivative:derivativeBound(4030n,hi(h0,4030n)-1n,H1,44n,100n),
 lowerCostDerivative:360n*3000n*101n-1000n*4030n*27n,
 lowerWeight:V1*V1-5n*(Q*Q/8n+eta*V1),
 chartSubdivision:(h0-eta)*Vmax-Q*Q/8n-eta*Vmax,
 secondDeriv:Q-Hmax-2n*Pmax,
 degreeTwo:Q-Hmax-3n*Pmax,
 degreeThreeLow:Q-Hmax-4n*200000000n,
 degreeThreeHigh:8n*200000000n-Q-3n*Hmax,
 degreeFourLow:Q*Q-6060000000n*hSplit-4n*eta*Q-2n*slack*Q,
 degreeFourHigh:4n*(hSplit-eta)-Q+2n*pCutHi,
 degreeFive:5n*(h0-eta)-Q+2n*pCutLow,
};
for(const [h,p] of [[h0,pCutLow],[hSplit,pCutHi],[H1,170000000n]]) {
 proof["small p/r=5/term1 "+p]=15n*h-Q-8n*p;
 proof["small p/r=5/term2 "+p]=5n*h-4n*p;
 proof["small p/r=5/term3 "+p]=3n*h+Q-4n*p;
}
for(const [k,v] of Object.entries(proof))if(v<=0n)throw Error(k+" "+v);
let least=Infinity,total=0;
for(const [h,K] of endpoints)for(const v of row(h,hi(h,4030n),K)) {
 least=Math.min(least,v.margin);total++;
}
console.log({scalarChecks:Object.keys(proof).length,degreeMasks:total,leastMaskMargin:least,
upperDirectMargin:Number(proof.upperDirect)/Number(Q*V1)});
