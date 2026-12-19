// Exact exponents for the block-level sublevel/Bombieri-Pila argument.
const Q=24000000000n; // supports all decimal thresholds, /75, and /8
const kappa=Q/1000000n,eta=Q/10000000n,mu=Q/20000n;
const h0=160590n*Q/1000000n,H=162500n*Q/1000000n;
function setup(h){
 const v=Q-h,p=98n*h/75n+kappa,T=p*(Q-2n*p)+eta*v;
 return {v,p,T,L:(3n*Q+9n*p-52n*h+55n*eta)*v+24n*T};
}
const {v,p,T,L}=setup(h0);
const q=d=>d*Q/1000n;
const max=(x,y)=>x>y?x:y;
const D6=2n*L+(10n*p-2n*Q)*v;
const D5=2n*L+(6n*p-Q)*v;
if(!(D6<q(140n)*v&&D5<q(300n)*v&&q(128n)*4n>q(509n)+4n*mu))throw Error("degree-drop thresholds");
const budgets=[[160590n,1512n,992n],[160750n,1495n,983n],[160900n,1478n,974n],[161050n,1461n,965n],[161200n,1444n,957n]];
const results=[];
for(const [hl,C4,C5] of budgets){
 const h=hl*Q/1000000n,{v,p,T,L}=setup(h);
 const cases=[];
 for(let tau=128n;tau<=146n;tau++){
  const E4=C4-8n*tau,E5=max(E4,C5-4n*tau);
  if(E4>=380n)cases.push([E4,tau,4n]);
  if(E5>=380n)cases.push([E5,tau,5n],[E5,tau,4n]);
 }
 for(const [E,tau,d] of cases){
 const r=(v+q(E))/8n;
 if(!(r*8n===v+q(E)&&(Q-H+q(E))/8n>q(tau)&&Q-H>q(tau)*2n+2n*r))throw Error("sublevel scaling");
 // The bound through the non-affine model terms is Gamma=2*tau+2*r.
 const A=(p-r)*v,B=L+(3n*p-2n*q(tau)-2n*r)*v;
 const Y2=d===4n?2n*max(A,B):max(2n*A,2n*A+B);
 if(d===5n&&!(2n*A>B))throw Error("Dirichlet shear");
 const M=2n*d*(h*v-T)-Y2;
 if(M<=0n)throw Error("block saving");
 results.push([Number(E)/1000,Number(tau)/1000,Number(d),Number(M)/Number(2n*d*Q*v)]);
 }
}
const min4=Math.min(...results.filter(r=>r[2]===4).map(r=>r[3])),min5=Math.min(...results.filter(r=>r[2]===5).map(r=>r[3]));
console.log({rowChecks:results.length,min4,min5});
