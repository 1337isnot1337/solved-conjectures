// Rational rectangle check for the three-degree rectangular fallback.
"use strict";
const Q=1000000000n,H0=159910000n,H1=162500000n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const t=p=>p*(Q-2n*p);
let n=0,mins={};
for(let h=H0;h<H1;h+=5000n){
 const H=min(h+5000n,H1),rlo=(100n*159510000n-47n*(H-H0))/100n,rhi=ceil(100n*159510000n-47n*(h-H0),100n);
 const P0=Q-ceil(247n*H,50n)-1000n,P1=ceil(197n*H,150n)+1000n;
 for(let p=P0;p<P1;p+=10000n){
  const P=min(p+10000n,P1),g0=h-ceil(t(P),Q-H)-100n,g1=H-t(p)/(Q-h)-100n;
  const a0=p-rhi,a1=P-rlo;
  const j0=min(42250000n+170n*(h-H0)/100n,a0-20000n),j1=min(42250000n+ceil(170n*(H-H0),100n),a1-20000n);
  const k0=8n*g0-30000n,k1=8n*g1-30000n;
  const m={a:a0,j:j0,degree3:d3(g0,a1,j1),vol:3n*j0+k0-Q-4n*P+10n*rlo,b0:j0-Q+2n*p+4n*rlo,
   quadTarget:k0>=3n*a1&&k0>Q-2n*p-4n*rlo?Q:4n*a0-k1,quadRound:k0-a1,quadTail:k0-4n*P+5n*rlo,quadStrip:k0-4n*P-H+Q,cubicStrip:Q-H-4n*rhi};
  for(const [key,v] of Object.entries(m)){if(v<=0n)throw Error([key,h,H,p,P,v].map(String));mins[key]=key in mins?min(mins[key],v):v;}
  n++;
 }
}
function d3(g,a,j){return (g*(2n*a+j)-a*j)/Q;}
console.log({n,minScaled:Object.fromEntries(Object.entries(mins).map(([k,v])=>[k,String(v)]))});
