// Erdős dot 2, #145. Genuinely linear D with B degree <=3, comparison 4.005.
// Range .157562 to .16027. The genuinely quartic B sliver has its own proof.
// r1=.1483-1.04(h-.15789). Delete all eight relative derivative sublevels
// and fixed slope-root neighborhoods on original components, not per chart.
// Four near roots force max(|W7|,|W8|) asymptotic to M by the -400 jet map;
// five force |W7| asymptotic to M by the order-seven determinant 160.
// The post-deletion jets thus force E<=8r'-v or E<=7r'-v respectively.
// The five-root bound is entirely inside E<.215, handled by root-free and
// one/pair modes. The three- and four-root checkers use the stronger jets.
// Since r1<h-mu, no surviving flag is at the stage width.
// Exact outward interval arithmetic for the cubic/quartic shear dichotomy.
// Run with Node. No oracle or floating-point decisions.
"use strict";
const Q=1000000000n, mu=1000n, slack=50000n;
const H0=157562000n,H1=160270000n,PH=207000000n,stepH=20000n,stepP=25000n;
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const ceil=(a,b)=>(a+b-1n)/b; // all uses have nonnegative numerator
const rNum=h=>25n*148300000n-26n*(h-157890000n);
const tNum=p=>p*(Q-2n*p);
let count=0,small=1n<<62n,ordinary=0,dual=0;
function verify(a,b,c,d,isLow){
 const t0=tNum(c)/(Q-a)+100n,t1=ceil(tNum(d),Q-b)+100n;
 const r0=rNum(b)/25n,r1=ceil(rNum(a),25n);
 const A0=c-r1,A1=d-r0;
 const j0=7n*(a-t1)-slack,j1=7n*(b-t0)-slack;
 const k0=9n*(a-t1)-slack,k1=9n*(b-t0)-slack;
 const m=[
  [t0-140000000n,"relative jet comparison"],
  [A0,"horizontal length"],[j0-A1,"cubic linear rounding"],[k0-A1,"quartic linear rounding"],
  [Q-b-4n*r1,"cubic strip error"],[Q-2n*d-3n*r1-j1,"nonzero cubic coefficient"],
  [4n*A0-k1,"quartic denominator comparable to reciprocal coefficient"],
  [k0-4n*d+5n*r0,"quartic fifth-order tail"],[k0-4n*d-b+Q,"quartic strip error"],
  [2n*j0+k0-Q-3n*d+9n*r0,"dual-section determinant"],
  [j0-Q+2n*c+4n*r0,"cubic denominator bound"],
  [6n*c-Q,"quartic reciprocal grows"],
 ];
 if(isLow){
  m.push([3n*j0-Q-3n*d+9n*r0,"ordinary cubic fit"],[3n*(c+r0)-Q,"nonnegative degree-two precision"],[6n*c-Q,"nonnegative degree-three precision"],[Q-6n*r1,"ordinary cubic dominates linear rounding"]);
  ordinary++;
 }else{
  m.push([2n*A0-j1,"no zero-denominator vector"]);dual++;
 }
 for(const [s,k] of m){if(s<=0n)throw Error(k+" at "+[a,b,c,d,s].map(String));small=min(small,s);}
 count++;
}
for(let a=H0;a<H1;a+=stepH){
 const b=min(a+stepH,H1),lo=Q-ceil(5010n*b,1000n)-mu,hi=ceil(4010n*b,3000n)+mu;
 for(const [start,end,isLow] of [[lo,PH,true],[PH,hi,false]]){
  for(let c=start;c<end;c+=stepP)verify(a,b,c,min(c+stepP,end),isLow);
 }
}
const v0=Q-H0,rp=(rNum(H0)+24n)/25n+20000n;
if(7n*rp-v0>=215000000n)throw Error("five-root low-total reduction");
if(8n*rp-v0>=365000000n)throw Error("four-root total cap");
if(!(rp<H0-50000n&&4n*H0/3n+536000n+97000000n<2n*(H0-50000n)))throw Error("no stage-width roots / root-free radius");
if(9n*slack<=0n)throw Error("strict saving");
console.log({count,ordinary,dual,smallestMarginScaled:String(small)});

;(()=>{
// Exact high-total three-root check after relative derivative localization.
// Exact six-dimensional cover for the four-root case with nonconstant linear D.
// Run: node check_cap_631_four_root_cover.js
function simplex(F,L,A){
 let best=F;
 for(let m=1;m<(1<<A.length);m++){
  let I=Array.from({length:A.length},(_,i)=>i).filter(i=>m>>i&1);
  for(let edge=0;edge<2;edge++){
   let N=I.length+edge, mat=I.map(i=>[...I.map(j=>A[i][j]),...(edge?[1]:[]),-L[i]]);
   if(edge)mat.push([...I.map(()=>1),0,1]);
   let ok=true;
   for(let j=0;j<N;j++){
    let k=j;for(let l=j+1;l<N;l++)if(Math.abs(mat[l][j])>Math.abs(mat[k][j]))k=l;
    if(Math.abs(mat[k][j])<1e-10){ok=false;break;}
    [mat[k],mat[j]]=[mat[j],mat[k]];
    const p=mat[j][j];for(let l=j;l<=N;l++)mat[j][l]/=p;
    for(let i=0;i<N;i++)if(i!==j){let c=mat[i][j];for(let l=j;l<=N;l++)mat[i][l]-=c*mat[j][l];}
   }
   if(!ok)continue;
   const r=I.map((i,j)=>mat[j][N]);
   if(r.some(x=>x<0)||r.reduce((a,b)=>a+b,0)>1.00000001)continue;
   let g=F;
   for(let j=0;j<I.length;j++){g+=L[I[j]]*r[j];for(let k=0;k<I.length;k++)g+=A[I[j]][I[k]]*r[j]*r[k]/2;}
   best=Math.min(best,g);
  }
 }
 return best;
}


function det(A){if(!A.length)return 1n;return A[0].reduce((d,a,i)=>d+(i%2?-a:a)*det(A.slice(1).map(row=>row.filter((_,j)=>i!==j))),0n);}

function onSimplex(F,L,A){
 if(L.length===1){
   const a=A[0][0],b=L[0];
   return F>0n && 2n*(F+b)+a>0n && (a<=0n || b>=0n || -b>=a || 2n*F*a>b*b);
 }
 if(L.length===2){
   const [l,m]=L,[a,b]=A[0],c=A[1][1];
   let ok=true;
   const check=(x,y,d)=>{
    if(d<0n){x=-x;y=-y;d=-d;}
    if(d>0n&&x>=0n&&y>=0n&&x+y<=d)
      if(2n*(F*d*d+(l*x+m*y)*d)+a*x*x+2n*b*x*y+c*y*y<=0n)ok=false;
   };
   check(0n,0n,1n);check(1n,0n,1n);check(0n,1n,1n);
   check(-l,0n,a);check(0n,-m,c);
   const d=a-2n*b+c,x=-l+m-b+c;
   check(x,d-x,d);check(-c*l+b*m,-a*m+b*l,a*c-b*b);
   return ok;
 }

 let pass=true;
 const check=(n,d)=>{
   if(d<0n){d=-d;n=n.map(x=>-x)}
   if(d===0n||n.some(x=>x<0n)||n.reduce((a,b)=>a+b,0n)>d)return;

   let val=2n*F*d*d;
   for(let i=0;i<A.length;i++){
    val+=2n*L[i]*n[i]*d;
    for(let j=0;j<A.length;j++)val+=A[i][j]*n[i]*n[j];
   }
   if(val<=0n)pass=false;
 };
 check(new Array(A.length).fill(0n),1n);
 for(let mask=1;mask<(1<<A.length);mask++){
  const I=Array.from({length:A.length},(_,i)=>i).filter(i=>mask>>i&1);
  for(const cap of [false,true]){
   let M=I.map(i=>[...I.map(j=>A[i][j]),...(cap?[1n]:[])]);
   let b=I.map(i=>-L[i]);
   if(cap){M.push([...I.map(()=>1n),0n]);b.push(1n)}
   const d=det(M),n=new Array(A.length).fill(0n);
   if(!d)continue; // A stationary flat on a face reaches some boundary face.
   I.forEach((i,k)=>n[i]=det(M.map((row,j)=>row.map((x,l)=>l===k?b[j]:x))));
   check(n,d);
  }
 }
 return pass;
}

const Q=12000000,mu=.00005,e=.0001,min=Math.min,max=Math.max;
function models(h,z,S){
 const rj=.14832-1.04*(h-.15789);const p=4*h/3+.000536,v=1-h,E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],T=2*z-p-e,q=v+E-7*rj,q8=v+E-8*rj;
 let list=[[min(T-s,8*T-2*E-7*mu,v-E-7*(z-T)-7*mu,z-T),0,[]]];
 for(let k=1;k<=3;k++){
  const b=S.slice(k).reduce((x,y)=>x+y,0);
  let R=S[k]+e;
  if(k<3)R=max(R,(6*rj-v-E+2*b)/(6-2*k)+e,(2*b+6*mu)/(7-2*k)+e);
  if(k===3){R=max(a+e,2*a-q+e);if(v+E-6*rj-2*a<=0)continue;}
  if(S[k-1]<=R)continue;
  for(let mask=0;mask<(1<<(k-1));mask++){
   if(Array.from({length:k-1},(_,i)=>i).some(i=>(mask>>i&1)&&S[i]-S[i+1]<=e))continue;
   let flags=[],l=0;for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){flags.push([l,i]);l=i+1;}
   let B=[],J=[],K=[],r=[],C=[];
   for(let [l,u] of flags){
    const d=i=>i*S[i]+S.slice(i).reduce((a,b)=>a+b,0),c=i=>i*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0);
    const bb=(i,n)=>{const t=S[i];return min(v+E-n*(rj-t),n===6?min(7*t+q,8*t+q8,9*t):n===7?min(8*t+q8,9*t):(n+1)*t)-2*d(i)-8*mu;};
    const order=t=>[6,7,8].reduce((j,i)=>bb(t,i)>bb(t,j)?i:j);
    const K0=order(l),K1=order(u),b=min(bb(l,K0),bb(u,K1));
    K.push([l,u,K0,K1]);B.push(b);J.push(c(u)/k+b/(2*k));r.push(S[l]);C.push(u-l+1);
   }
   const possible=min(S[k-1]-R,...B,...J.map(j=>j-R),k===3?v+E-6*rj-2*a:1);
   if(possible<=0)continue;
   const F=2*z-p-R,L=r.map(t=>2*(R-t));
   const A=r.map((t,i)=>r.map((u,j)=>i===j?t+J[i]+B[i]/(2*C[i])-2*R:min(t,u)+min(J[i],J[j])-2*R));
   list.push([min(possible,simplex(F,L,A)),k,K]);
  }
 }
 return list.sort((a,b)=>b[0]-a[0]);
}

function checkExact(X,k,K){
 const q=600n*BigInt(Q),m=600n*600n,e=1200n*600n,kap=6432n*600n;
 const [h,z,...S]=X.map(t=>300n*BigInt(2*t)),s=S[0],a=S[3],p=4n*h/3n+kap,v=q-h;
 const E=S.reduce((a,b)=>a+b,0n),rj=1779840n*600n-26n*(h-1894680n*600n)/25n,s7=v+E-7n*rj,s8=v+E-8n*rj;
 const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
 if(!k){let R=2n*z-p-e;return min(R-s,8n*R-2n*E-7n*m,v-E-7n*(z-R)-7n*m,z-R)>0n;}
 const k0=BigInt(k),b=S.slice(k).reduce((a,b)=>a+b,0n);
 let R=S[k]+e;
 if(k<3)R=max(R,(6n*rj-v-E+2n*b)/(6n-2n*k0)+e,(2n*b+6n*m)/(7n-2n*k0)+e);
 if(k===3){R=max(a+e,2n*a-s7+e);if(v+E-6n*rj-2n*a<=0n)return false;}
 if(S[k-1]<=R)return false;
 const B=[],J=[],C=[],r=[];
 for(let [l,u,K0,K1] of K){
  if(l>0&&S[l-1]-S[l]<=e)return false;
  const d=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n),c=i=>BigInt(i)*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0n);
  const bb=(i,n)=>{const t=S[i];return min(v+E-n*(rj-t),n===6n?min(7n*t+s7,8n*t+s8,9n*t):n===7n?min(8n*t+s8,9n*t):(n+1n)*t)-2n*d(i)-8n*m;};
  const b=min(bb(l,BigInt(K0)),bb(u,BigInt(K1)));
  // use a common scale of 12 for all simplex coefficients
  const j=12n*c(u)/k0+6n*b/k0;
  if(b<=0n||j<=12n*R)return false;
  B.push(b);J.push(j);r.push(S[l]);C.push(BigInt(u-l+1));
 }
 const F=12n*(2n*z-p-R),L=r.map(t=>24n*(R-t));
 const A=r.map((t,i)=>r.map((u,j)=>i===j?12n*t+J[i]+6n*B[i]/C[i]-24n*R:12n*min(t,u)+min(J[i],J[j])-24n*R));
 return onSimplex(F,L,A);
}


const roots=([h,d,l,g,E])=>{const z=h+d,s=z-l,u=s-g;return [h,z,s,u,E-s-u,0];};
const coeff=[
 [[14,48,0,0,0],3*Q+21*6432+48*600],
 [[51,25,-25,0,0],93751680],
 [[-1,-1,1,1,0],-960000],
 [[2,2,-2,-1,-1],-480000],
 [[-3,-3,3,2,1],0],
 [[-1,3,3,0,0],3*(6432+2400)],
];
function tighten(lo,hi){
 for(let iter=0;iter<4;iter++){
  let changed=false;
  for (const [A,C] of coeff){
   let low=0;for(let i=0;i<5;i++)low+=A[i]*(A[i]>0?lo[i]:hi[i]);
   if(low>C)return false;
   for(let i=0;i<5;i++)if(A[i]>0){
    const u=lo[i]+Math.ceil((C-low)/A[i]);if(u<hi[i]){hi[i]=u;changed=true;}
   }else if(A[i]<0){
    const u=hi[i]+Math.floor((C-low)/A[i]);if(u>lo[i]){lo[i]=u;changed=true;}
   }
  }
  if(!changed)break;
 }
 return true;
}
function run(limit=25000){
 let visits=0,dead=0,leaves=0,depth=0,method=[0,0,0,0],fail=null,cornerChecks=0;
 let stack=[[[1890744,-600,0,0,2580000],[1923240,240000,840000,1100000,5335488],0]];
 while(stack.length){
  if(++visits>limit){fail='visit limit';break;}
  const [lo,hi,d]=stack.pop();depth=max(depth,d);
  if(!tighten(lo,hi)){dead++;continue;}
  const [h,z,...r]=roots(lo.map((x,i)=>(x+hi[i])/(2*Q)));
  const list=models(h,z,r);
  let found=false;
  for(const [score,k,K] of list){
   if(score<=0)continue;
   let pass=true;
   for(let c=0;c<32;c++){
    const T=lo.map((x,i)=>c>>i&1?hi[i]:x);
    cornerChecks++;
    if(!checkExact(roots(T),k,K)){pass=false;break;}
   }
   if(pass){found=true;leaves++;method[k]++;break;}
  }
  if(found)continue;
  let j=0;
  const weight=[2,4,3,2,1];
  for(let i=1;i<5;i++)if((hi[i]-lo[i])*weight[i]>(hi[j]-lo[j])*weight[j])j=i;
  const mid=Math.floor((lo[j]+hi[j])/2);
  if(mid<=lo[j]||mid>=hi[j]){fail={lo,hi,list};break;}
  const a=lo.slice(),b=hi.slice();a[j]=mid;b[j]=mid;
  stack.push([a,hi,d+1],[lo,b,d+1]);
 }
 return {visits,dead,leaves,depth,method,fail,cornerChecks};
}


const result=run(40000);
if(result.fail||result.leaves===0)throw Error(JSON.stringify(result));
console.log(result);

})();
;(()=>{
// Exact six-dimensional cover for the four-root case with nonconstant linear D.
// Run: node check_cap_631_four_root_cover.js
function simplex(F,L,A){
 let best=F;
 for(let m=1;m<(1<<A.length);m++){
  let I=Array.from({length:A.length},(_,i)=>i).filter(i=>m>>i&1);
  for(let edge=0;edge<2;edge++){
   let N=I.length+edge, mat=I.map(i=>[...I.map(j=>A[i][j]),...(edge?[1]:[]),-L[i]]);
   if(edge)mat.push([...I.map(()=>1),0,1]);
   let ok=true;
   for(let j=0;j<N;j++){
    let k=j;for(let l=j+1;l<N;l++)if(Math.abs(mat[l][j])>Math.abs(mat[k][j]))k=l;
    if(Math.abs(mat[k][j])<1e-10){ok=false;break;}
    [mat[k],mat[j]]=[mat[j],mat[k]];
    const p=mat[j][j];for(let l=j;l<=N;l++)mat[j][l]/=p;
    for(let i=0;i<N;i++)if(i!==j){let c=mat[i][j];for(let l=j;l<=N;l++)mat[i][l]-=c*mat[j][l];}
   }
   if(!ok)continue;
   const r=I.map((i,j)=>mat[j][N]);
   if(r.some(x=>x<0)||r.reduce((a,b)=>a+b,0)>1.00000001)continue;
   let g=F;
   for(let j=0;j<I.length;j++){g+=L[I[j]]*r[j];for(let k=0;k<I.length;k++)g+=A[I[j]][I[k]]*r[j]*r[k]/2;}
   best=Math.min(best,g);
  }
 }
 return best;
}


function det(A){if(!A.length)return 1n;return A[0].reduce((d,a,i)=>d+(i%2?-a:a)*det(A.slice(1).map(row=>row.filter((_,j)=>i!==j))),0n);}

function onSimplex(F,L,A){
 if(L.length===1){
   const a=A[0][0],b=L[0];
   return F>0n && 2n*(F+b)+a>0n && (a<=0n || b>=0n || -b>=a || 2n*F*a>b*b);
 }
 if(L.length===2){
   const [l,m]=L,[a,b]=A[0],c=A[1][1];
   let ok=true;
   const check=(x,y,d)=>{
    if(d<0n){x=-x;y=-y;d=-d;}
    if(d>0n&&x>=0n&&y>=0n&&x+y<=d)
      if(2n*(F*d*d+(l*x+m*y)*d)+a*x*x+2n*b*x*y+c*y*y<=0n)ok=false;
   };
   check(0n,0n,1n);check(1n,0n,1n);check(0n,1n,1n);
   check(-l,0n,a);check(0n,-m,c);
   const d=a-2n*b+c,x=-l+m-b+c;
   check(x,d-x,d);check(-c*l+b*m,-a*m+b*l,a*c-b*b);
   return ok;
 }

 let pass=true;
 const check=(n,d)=>{
   if(d<0n){d=-d;n=n.map(x=>-x)}
   if(d===0n||n.some(x=>x<0n)||n.reduce((a,b)=>a+b,0n)>d)return;

   let val=2n*F*d*d;
   for(let i=0;i<A.length;i++){
    val+=2n*L[i]*n[i]*d;
    for(let j=0;j<A.length;j++)val+=A[i][j]*n[i]*n[j];
   }
   if(val<=0n)pass=false;
 };
 check(new Array(A.length).fill(0n),1n);
 for(let mask=1;mask<(1<<A.length);mask++){
  const I=Array.from({length:A.length},(_,i)=>i).filter(i=>mask>>i&1);
  for(const cap of [false,true]){
   let M=I.map(i=>[...I.map(j=>A[i][j]),...(cap?[1n]:[])]);
   let b=I.map(i=>-L[i]);
   if(cap){M.push([...I.map(()=>1n),0n]);b.push(1n)}
   const d=det(M),n=new Array(A.length).fill(0n);
   if(!d)continue; // A stationary flat on a face reaches some boundary face.
   I.forEach((i,k)=>n[i]=det(M.map((row,j)=>row.map((x,l)=>l===k?b[j]:x))));
   check(n,d);
  }
 }
 return pass;
}

const Q=12000000,mu=.000001,e=.0001,min=Math.min,max=Math.max;
function models(h,z,S){
 const p=4*h/3+.000536,v=1-h,E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],T=2*z-p-e,rj=.14832-1.04*(h-.15789),q=v+E-7*rj;
 let list=[[min(T-s,8*T-2*E-7*mu,v-E-7*(rj-T)-7*mu,z-T),0,[]]];
 for(let k=1;k<=3;k++){
  const b=S.slice(k).reduce((x,y)=>x+y,0);
  let R=S[k]+e;
  if(k<3)R=max(R,(6*rj-v-E+2*b)/(6-2*k)+e,(2*b+6*mu)/(7-2*k)+e);
  if(k===3){R=max(a+e,2*a-q+e);if(v+E-6*rj-2*a<=0)continue;}
  if(S[k-1]<=R)continue;
  for(let mask=0;mask<(1<<(k-1));mask++){
   if(Array.from({length:k-1},(_,i)=>i).some(i=>(mask>>i&1)&&S[i]-S[i+1]<=e))continue;
   let flags=[],l=0;for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){flags.push([l,i]);l=i+1;}
   let B=[],J=[],K=[],r=[],C=[];
   for(let [l,u] of flags){
    const d=i=>i*S[i]+S.slice(i).reduce((a,b)=>a+b,0),c=i=>i*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0);
    const bb=(i,n)=>{const t=S[i];return min(v+E-n*(rj-t),n===6?min(7*t+q,8*t):(n+1)*t)-2*d(i)-8*mu;};
    const order=t=>[6,7,8].reduce((j,i)=>bb(t,i)>bb(t,j)?i:j);
    const K0=order(l),K1=order(u),b=min(bb(l,K0),bb(u,K1));
    K.push([l,u,K0,K1]);B.push(b);J.push(c(u)/k+b/(2*k));r.push(S[l]);C.push(u-l+1);
   }
   const possible=min(S[k-1]-R,...B,...J.map(j=>j-R),k===3?v+E-6*rj-2*a:1);
   if(possible<=0)continue;
   const F=2*z-p-R,L=r.map(t=>2*(R-t));
   const A=r.map((t,i)=>r.map((u,j)=>i===j?t+J[i]+B[i]/(2*C[i])-2*R:min(t,u)+min(J[i],J[j])-2*R));
   list.push([min(possible,simplex(F,L,A)),k,K]);
  }
 }
 return list.sort((a,b)=>b[0]-a[0]);
}

function checkExact(X,k,K){
 const q=1200n*BigInt(Q),m=12n*1200n,e=1200n*1200n,kap=6432n*1200n;
 const [h,z,...S]=X.map(t=>600n*BigInt(2*t)),s=S[0],a=S[3],p=4n*h/3n+kap,v=q-h;
 const E=S.reduce((a,b)=>a+b,0n),rj=1779840n*1200n-26n*(h-1894680n*1200n)/25n,s7=v+E-7n*rj;
 const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
 if(!k){let R=2n*z-p-e;return min(R-s,8n*R-2n*E-7n*m,v-E-7n*(rj-R)-7n*m,z-R)>0n;}
 const k0=BigInt(k),b=S.slice(k).reduce((a,b)=>a+b,0n);
 let R=S[k]+e;
 if(k<3)R=max(R,(6n*rj-v-E+2n*b)/(6n-2n*k0)+e,(2n*b+6n*m)/(7n-2n*k0)+e);
 if(k===3){R=max(a+e,2n*a-s7+e);if(v+E-6n*rj-2n*a<=0n)return false;}
 if(S[k-1]<=R)return false;
 const B=[],J=[],C=[],r=[];
 for(let [l,u,K0,K1] of K){
  if(l>0&&S[l-1]-S[l]<=e)return false;
  const d=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n),c=i=>BigInt(i)*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0n);
  const bb=(i,n)=>{const t=S[i];return min(v+E-n*(rj-t),n===6n?min(7n*t+s7,8n*t):(n+1n)*t)-2n*d(i)-8n*m;};
  const b=min(bb(l,BigInt(K0)),bb(u,BigInt(K1)));
  // use a common scale of 12 for all simplex coefficients
  const j=12n*c(u)/k0+6n*b/k0;
  if(b<=0n||j<=12n*R)return false;
  B.push(b);J.push(j);r.push(S[l]);C.push(BigInt(u-l+1));
 }
 const F=12n*(2n*z-p-R),L=r.map(t=>24n*(R-t));
 const A=r.map((t,i)=>r.map((u,j)=>i===j?12n*t+J[i]+6n*B[i]/C[i]-24n*R:12n*min(t,u)+min(J[i],J[j])-24n*R));
 return onSimplex(F,L,A);
}

const roots=([h,z,s,u,E,d])=>[h,z,s,u,(E-s-u+d)/2,(E-s-u-d)/2];
const coeff=[
 [[1,-1,0,0,0,0],12],
 [[-34,48,0,0,0,0],3*Q+21*6432+48*12],
 [[0,-1,1,0,0,0],0],
 [[26,0,25,0,0,0],93751680],
 [[183,0,0,0,25,0],200*1779840+208*1894680-25*Q], // s <= r1(h)
 [[0,0,-1,1,0,0],0],
 [[0,0,1,1,-1,1],0],
 [[0,0,-1,-3,1,1],0],
 [[-4,6,-3,0,0,0],3*(6432+2400)],
];
function tighten(lo,hi){
 for(let iter=0;iter<4;iter++){
  let changed=false;
  for (const [A,C] of coeff){
   let low=0;for(let i=0;i<6;i++)low+=A[i]*(A[i]>0?lo[i]:hi[i]);
   if(low>C)return false;
   for(let i=0;i<6;i++)if(A[i]>0){
    const u=lo[i]+Math.ceil((C-low)/A[i]);if(u<hi[i]){hi[i]=u;changed=true;}
   }else if(A[i]<0){
    const u=hi[i]+Math.floor((C-low)/A[i]);if(u>lo[i]){lo[i]=u;changed=true;}
   }
  }
  if(!changed)break;
 }
 return true;
}
function run(limit=25000){
 let visits=0,dead=0,leaves=0,depth=0,method=[0,0,0,0],fail=null,cornerChecks=0;
 let stack=[[[1890744,1890732,0,0,2580000,0],[1923240,2116200,2116200,2116200,4380000,2116200],0]];
 while(stack.length){
  if(++visits>limit){fail='visit limit';break;}
  const [lo,hi,d]=stack.pop();depth=max(depth,d);
  if(!tighten(lo,hi)){dead++;continue;}
  const [h,z,...r]=roots(lo.map((x,i)=>(x+hi[i])/(2*Q)));
  const list=models(h,z,r);
  let found=false;
  for(const [score,k,K] of list){
   if(score<=0)continue;
   let pass=true;
   for(let c=0;c<64;c++){
    const T=lo.map((x,i)=>c>>i&1?hi[i]:x);
    cornerChecks++;
    if(!checkExact(roots(T),k,K)){pass=false;break;}
   }
   if(pass){found=true;leaves++;method[k]++;break;}
  }
  if(found)continue;
  let j=0;
  const weight=[1,3,1.5,1.5,1,1];
  for(let i=1;i<6;i++)if((hi[i]-lo[i])*weight[i]>(hi[j]-lo[j])*weight[j])j=i;
  const mid=Math.floor((lo[j]+hi[j])/2);
  if(mid<=lo[j]||mid>=hi[j]){fail={lo,hi,list};break;}
  const a=lo.slice(),b=hi.slice();a[j]=mid;b[j]=mid;
  stack.push([a,hi,d+1],[lo,b,d+1]);
 }
 return {visits,dead,leaves,depth,method,fail,cornerChecks};
}

for(const H of [1890744n,1923240n]){
 const q=48n*BigInt(Q),h=48n*H,m=576n,v=q-h,p=64n*H+308736n,e=57600n;
 const top=(3n*q+7n*p-2n*v)/16n+m;
 if(!(48n*2116200n>=top&&4n*top<v&&v<5n*top))throw Error("raw stop");
 for(const z of [h-m,top]){
  const R=2n*z-p-e,E=4n*(R-e);
  if(!(R<z&&8n*R-2n*E-7n*m>0n&&v-E-7n*(z-R)-7n*m>0n))throw Error("root-free endpoint");
 }
}
const result=run();
if(result.fail||result.leaves===0)throw Error(JSON.stringify(result));
console.log(result);

})();