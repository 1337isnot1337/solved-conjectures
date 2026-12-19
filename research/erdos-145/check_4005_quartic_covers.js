// Erdős dot 2, #145. Widened constant-D quartic contours and eligibility.
// Uses the tuned r3 and quartic j from check_4005_tuned_radii.js.
// Scope is the lower quartic-discriminant case, not a full moment theorem.
// Quartic discriminants at comparison 4.003. Same jet exclusions and
// eligibility as cap-630-full-quartic-complete.md. Weak data use r3=.16310
// and strong data r4=.15830 at the old reference h=.15789. Separate p
// bounds are mandatory; in particular the strong probe uses six p bands.
// The degree-four cubic branch may use the extra linear-error coordinate
// from check_4003_dual_shear.js; its j is no larger than the square j.
// Four close roots, nonzero sextic discriminant (including square leading coefficient).
// Exact affine box pruning and rational simplex positivity; floating point proposes modes only.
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

let pUp=0,pDown=0,lowBound=0,useTight=false; const mu=.000001,e=.00002,min=Math.min,max=Math.max;
function models(h,z,S,r0,f){
 const p=4*h/3+.000543-pUp/Q,v=1-h,E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],T=2*z-p-e,q=f?v+E-7*r0:a;
 let list=[[min(T-s,8*T-2*E-7*mu,v-E-7*(r0-T)-7*mu,z-T),0,[]]];
 for(let k=1;k<=3;k++){
  const b=S.slice(k).reduce((x,y)=>x+y,0);
  let R=S[k]+e;
  if(k<3)R=max(R,(6*r0-v-E+2*b)/(6-2*k)+e,(2*b-q+6*mu)/(7-2*k)+e,(2*b+6*mu)/(8-2*k)+e);
  if(k===3){R=max(a+e,2*a-q+e);if(v+E-6*r0-2*a<=0)continue;}
  if(S[k-1]<=R)continue;
  for(let mask=0;mask<(1<<(k-1));mask++){
   if(Array.from({length:k-1},(_,i)=>i).some(i=>(mask>>i&1)&&S[i]-S[i+1]<=e))continue;
   let flags=[],l=0;for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){flags.push([l,i]);l=i+1;}
   let B=[],J=[],K=[],r=[],C=[];
   for(let [l,u] of flags){
    const d=i=>i*S[i]+S.slice(i).reduce((a,b)=>a+b,0),c=i=>i*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0);
    const bb=(i,n)=>{const t=S[i];return min(v+E-n*(r0-t),n===6?min(7*t+q,8*t):(n+1)*t)-2*d(i)-8*mu;};
    const order=t=>[6,7,8].reduce((j,i)=>bb(t,i)>bb(t,j)?i:j);
    const K0=order(l),K1=order(u),b=min(bb(l,K0),bb(u,K1));
    K.push([l,u,K0,K1]);B.push(b);J.push(c(u)/k+b/(2*k));r.push(S[l]);C.push(u-l+1);
   }
   const possible=min(S[k-1]-R,...B,...J.map(j=>j-R),k===3?v+E-6*r0-2*a:1);
   if(possible<=0)continue;
   const F=2*z-p-R,L=r.map(t=>2*(R-t));
   const A=r.map((t,i)=>r.map((u,j)=>i===j?t+J[i]+B[i]/(2*C[i])-2*R:min(t,u)+min(J[i],J[j])-2*R));
   list.push([min(possible,simplex(F,L,A)),k,K]);
  }
 }
 return list.sort((a,b)=>b[0]-a[0]);
}

function checkExact(X,k,K,rForm,f){
 const q=12000n*BigInt(Q),m=12n*12000n,e=240n*12000n,kap=6516n*12000n;
 const [h,z,...S]=X.map(t=>6000n*BigInt(2*t)),s=S[0],a=S[3],p=4n*h/3n+kap-BigInt(pUp)*12000n,v=q-h;
 const E=S.reduce((a,b)=>a+b,0n),[R0,S0]=rForm.map(BigInt),r0=12000n*(R0+24n)-S0*(h-12000n*1894680n)/100n,s7=f?v+E-7n*r0:a;
 const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
 if(!k){let R=2n*z-p-e;return min(R-s,8n*R-2n*E-7n*m,v-E-7n*(r0-R)-7n*m,z-R)>0n;}
 const k0=BigInt(k),b=S.slice(k).reduce((a,b)=>a+b,0n);
 let R=S[k]+e;
 if(k<3)R=max(R,(6n*r0-v-E+2n*b)/(6n-2n*k0)+e,(2n*b-s7+6n*m)/(7n-2n*k0)+e,(2n*b+6n*m)/(8n-2n*k0)+e);
 if(k===3){R=max(a+e,2n*a-s7+e);if(v+E-6n*r0-2n*a<=0n)return false;}
 if(S[k-1]<=R)return false;
 const B=[],J=[],C=[],r=[];
 for(let [l,u,K0,K1] of K){
  if(l>0&&S[l-1]-S[l]<=e)return false;
  const d=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n),c=i=>BigInt(i)*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0n);
  const bb=(i,n)=>{const t=S[i];return min(v+E-n*(r0-t),n===6n?min(7n*t+s7,8n*t):(n+1n)*t)-2n*d(i)-8n*m;};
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


function newModels(h,z,S,r0,f,bl){
 const p=4*h/3+.000543-pUp/Q,v=1-h,b0=1-2*(lowBound===0?4*h/3+.000543-pDown/Q:lowBound===1?1-5*h-.001627:.20375+3.25*(h-.15925)),E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],qe=f?v+E-7*r0:a;
 const W=(r,n)=>min(v+E-n*(r0-r),n===6?min(7*r+qe,8*r):(n+1)*r);
 const J=(r,d)=>max(2*(p-r),b0-3*r,b0-d,0), ord=r=>[6,7,8].reduce((j,i)=>W(r,i)>W(r,j)?i:j);
 let T=s+e,order=ord(T),wt=W(T,order),out=[[min(z-T,r0-T,wt-2*E,6*(z-T)-max(2*(p-T),b0-3*T,b0+E-wt,0)),0,[[0,0,order,order]]]];
 for(let k=1;k<=3;k++){
  const b=S.slice(k).reduce((a,b)=>a+b,0),Rlow=S[k]+e;
  let R=Rlow;
  if(k<3)R=max(R,(6*r0-v-E+2*b)/(6-2*k)+e,(2*b-qe+6*mu)/(7-2*k)+e,(2*b+6*mu)/(8-2*k)+e);
  if(k===3){R=max(a+e,2*a-qe+e);if(v+E-6*r0-2*a<=0)continue;}
  if(R>=S[k-1])continue;
  for(let mask=0;mask<(1<<(k-1));mask++){
   if(Array.from({length:k-1},(_,i)=>i).some(i=>(mask>>i&1)&&S[i]-S[i+1]<=e))continue;
   let l=0,K=[],B=[],Jv=[],r=[],C=[];
   const d=i=>i*S[i]+S.slice(i).reduce((a,b)=>a+b,0);
   for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){
    const K0=ord(S[l]),K1=ord(S[i]);
    K.push([l,i,K0,K1]);B.push(min(W(S[l],K0)-2*d(l),W(S[i],K1)-2*d(i))-8*mu);
    Jv.push(J(S[i],d(i)));r.push(S[l]);C.push(i-l+1);l=i+1;
   }
   const J0=J(Rlow,k*Rlow+b),F=6*(z-R)-J0,L=r.map(t=>12*(R-t));
   const A=r.map((t,i)=>r.map((u,j)=>i===j?12*(t-R)+2*(J0-Jv[i])+6*B[i]/C[i]:12*(min(t,u)-R)+2*(J0-max(Jv[i],Jv[j]))));
   out.push([min(S[k-1]-R,...B,simplex(F,L,A)),k,K]);
  }
 }
 return out;
}
function newExact(X,rForm,k,K,f,bl){
 const Scale=12000n,Qe=12000000n*Scale,m=12n*Scale,e=240n*Scale,kap=6516n*Scale;
 const [h,z,...S]=X.map(t=>6000n*BigInt(2*t)),s=S[0],a=S[3],p=4n*h/3n+kap-BigInt(pUp)*12000n,v=Qe-h,b0=Qe-2n*(lowBound===0?4n*h/3n+kap-BigInt(pDown)*Scale:lowBound===1?Qe-5n*h-19524n*Scale:2445000n*Scale+13n*(h-1911000n*Scale)/4n),E=S.reduce((a,b)=>a+b,0n);
 const [R0,S0]=rForm.map(BigInt),r0=Scale*(R0+24n)-S0*(h-Scale*1894680n)/100n,qe=f?v+E-7n*r0:a;
 const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
 const W=(r,n)=>min(v+E-n*(r0-r),n===6n?min(7n*r+qe,8n*r):(n+1n)*r);
 const J=(r,d)=>max(2n*(p-r),b0-3n*r,b0-d,0n);
 if(!k){const T=s+e,wt=W(T,BigInt(K[0][2]));return min(z-T,r0-T,wt-2n*E,6n*(z-T)-max(2n*(p-T),b0-3n*T,b0+E-wt,0n))>0n;}
 const k0=BigInt(k), b=S.slice(k).reduce((a,b)=>a+b,0n),Rlow=S[k]+e;
 let R=Rlow;
 if(k<3)R=max(R,(6n*r0-v-E+2n*b)/(6n-2n*k0)+e,(2n*b-qe+6n*m)/(7n-2n*k0)+e,(2n*b+6n*m)/(8n-2n*k0)+e);
 if(k===3){R=max(a+e,2n*a-qe+e);if(v+E-6n*r0-2n*a<=0n)return false;}
 if(S[k-1]<=R)return false;
 const B=[],Jv=[],C=[],r=[];
 for(const [l,u,K0,K1] of K){
  if(l>0&&S[l-1]-S[l]<=e)return false;
  const d=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n);
  const beta=min(W(S[l],BigInt(K0))-2n*d(l),W(S[u],BigInt(K1))-2n*d(u))-8n*m;
  if(beta<=0n)return false;
  B.push(beta);Jv.push(J(S[u],d(u)));C.push(BigInt(u-l+1));r.push(S[l]);
 }
 const J0=J(Rlow,k0*Rlow+b),F=6n*(z-R)-J0,L=r.map(t=>12n*(R-t));
 const A=r.map((t,i)=>r.map((u,j)=>i===j?12n*(t-R)+2n*(J0-Jv[i])+6n*B[i]/C[i]:12n*(min(t,u)-R)+2n*(J0-max(Jv[i],Jv[j]))));
 return onSimplex(F,L,A);
}

const Q=12000000;
function roots([h,z,s,g,E,d]){const u=s-g;return [h,z,s,u,(E-s-u+d)/2,(E-s-u-d)/2];}
function eqs([R,S],sep,knd,typ){
 const H0=1894680;
 let ret=[
 [[1,-1,0,0,0,0],12],
 [[-12,34,0,0,0,0],4*Q+6*(6516-pUp)+34*12],
 [[0,-1,1,0,0,0],0],
 [[0,0,-1,0,0,0],-1390800],
 [[S,0,100,0,0,0],100*R+S*H0],
 [[0,0,2,-1,-1,1],0], // a >= 0
 [[0,0,-4,3,1,1],0], // w <= u
 [[-4,6,-3,0,0,0],3*(6516+480-pUp)],
 [[8*S-100,0,0,0,100,0],800*(R+24)+8*S*H0-100*Q],
 ];
 if(sep)ret.push([[14*S-200,0,200,-100,100,100],1400*(R+24)+14*S*H0-200*Q]);
 else ret.push([[0,0,0,0,0,1],1200]);

 const d=1200;
 if(knd===0)ret.push([[0,0,4,-3,-1,-1],2*d]);
 if(knd===1)ret.push([[0,0,-2,1,1,0],d]);
 if(knd===2)ret.push([[14*S-200,0,200,-100,100,0],100*d-200*Q+1400*(R+24)+14*S*H0]);
 if(knd===3)ret.push([[6*S-100,0,200,-100,0,0],100*d-100*Q+600*(R+24)+6*S*H0]);
 if(typ===0)ret.push([[28*S-400,0,0,0,300,0],2800*(R+24)+28*S*H0-400*Q+400*3000]);
 if(typ===1)ret.push([[0,0,-8,4,3,0],4*3000]);
 if(typ===2)ret.push([[12*S-200,0,0,0,100,0],1200*(R+24)+12*S*H0-200*Q+200*3000]);
 // p lower bound <= p upper bound.
 ret.push([[-19,0,0,0,0,0],3*(6516+19524-pUp-Q)]);
 ret.push([[23,0,0,0,0,0],12*(6516-pUp-2445000+3.25*1911000)]);
 return ret.map(([a,b])=>[a.map(BigInt),BigInt(b)]);
}
const chordNodes=[[2436000n,1717885n],[2472000n,1725663n],[2508000n,1732929n],[2544000n,1739682n],[2604000n,1749797n]];
function tighten(lo,hi,coeff){
 for(let it=0;it<4;it++){let changed=false;
  for(const [A,C] of coeff){
   let x=0n;for(let i=0;i<6;i++)x+=A[i]*BigInt(A[i]>0n?lo[i]:hi[i]);
   if(x>C)return false;
   for(let i=0;i<6;i++)if(A[i]){
     const a=A[i]>0n?A[i]:-A[i],n=Number((C-x+a-1n)/a);
     if(!Number.isSafeInteger(n))throw Error("unsafe bounds");
     if(A[i]>0n){if(lo[i]+n<hi[i]){hi[i]=lo[i]+n;changed=true;}}
     else if(hi[i]-n>lo[i]){lo[i]=hi[i]-n;changed=true;}
   }
  }if(!changed)break;
 }return true;
}
function run(R,S,isTight,limit,up,down,lb){pUp=up;pDown=down;lowBound=lb;useTight=isTight;
 let visits=0,dead=0,leaves=0,depth=0,method=Array.from({length:2},()=>[0,0,0,0]),fail=null,cornerChecks=0;
 let stack=[],cs=[];
 for(const sep of [false,true])for(const knd of [0,1,2,3])for(const typ of isTight?[-1]:[0,1,2]){
  stack.push([[1890744,1890732,0,0,2580000,sep?1200:0],[1950960,2136000,R,R,5600000,sep?R:1200],0,cs.length]);
  if(lowBound===1)stack.at(-1)[1][0]=1909560;
  if(lowBound===2)stack.at(-1)[0][0]=1909560;
  cs.push(eqs([R,S],sep,knd,typ));
 }
 while(stack.length){
  if(++visits>limit){fail='visit limit';break;}
  const [lo,hi,d,kind]=stack.pop();depth=max(depth,d);
  if(!tighten(lo,hi,cs[kind])){dead++;continue;}
  const [h,z,...r]=roots(lo.map((x,i)=>(x+hi[i])/2)).map(x=>x/Q),q=(R+24)/Q-S/100*(h-1894680/Q);
  const bl=h>=.15925?1:0;
  const list=[...models(h,z,r,q,0).map(a=>[...a,0,0]),...models(h,z,r,q,1).map(a=>[...a,0,1]),...newModels(h,z,r,q,0,bl).map(a=>[...a,1,0]),...newModels(h,z,r,q,1,bl).map(a=>[...a,1,1])].sort((a,b)=>b[0]-a[0]);
  let found=false;
  for(const [score,k,K,neww,f] of list){if(score<=0)continue;
   let pass=true;
   for(let c=0;c<64;c++){const T=roots(lo.map((x,i)=>c>>i&1?hi[i]:x));cornerChecks++;
    if(!(neww?newExact(T,[R,S],k,K,f,bl):checkExact(T,k,K,[R,S],f))){pass=false;break;}}
   if(pass){found=true;leaves++;method[neww][k]++;break;}
  }
  if(found)continue;
  let j=0;const weight=[2,4,3,2,1,2];
  for(let i=1;i<6;i++)if((hi[i]-lo[i])*weight[i]>(hi[j]-lo[j])*weight[j])j=i;
  const mid=Math.floor((lo[j]+hi[j])/2);
  if(mid<=lo[j]||mid>=hi[j]){fail={lo,hi,list,kind};break;}
  const a=lo.slice(),b=hi.slice();a[j]=mid;b[j]=mid;
  stack.push([a,hi,d+1,kind],[lo,b,d+1,kind]);
 }
 return {visits,dead,leaves,depth,method,fail,cornerChecks};
}

const weak=[[0,42000,0],[42000,0,1],[42000,0,2]],strong=[[0,12000,0],[12000,24000,0],[24000,36000,0],[36000,42000,0],[42000,0,1],[42000,0,2]];
for(const tight of [false,true]){
 let leaves=0,corners=0;
 for(const [up,dn,L] of tight?strong:weak){
   const x=run(tight?1904400:1959600,tight?58:45,tight,50000,up,dn,L);
   if(x.fail)throw Error(JSON.stringify({up,dn,L,tight,...x}));
   leaves+=x.leaves;corners+=x.cornerChecks;
 }
 console.log({tight,leaves,corners});
}

;(()=>{
"use strict";
const Q=1000000000n,H0=157562000n,H1=162580000n,step=5000n;
let best=Q,n=0;
for(let h=H0;h<H1;h+=step){
 const H=h+step<H1?h+step:H1;
 const p0=Q-5n*H-1627000n,p1=203750000n+13n*(h-159250000n)/4n;
 // For h below .15925 the second line is still a valid lower bound;
 // integer division truncation is guarded by one scaled unit.
 const p=p0>p1-1n?p0:p1-1n,t=p*(Q-2n*p)/(Q-h)+100n;
 const j=4n*(H-t)-230000n,r4=(100n*158700000n-58n*(h-157890000n)+99n)/100n;
 const r3p=(100n*163302000n-45n*(h-157890000n)+99n)/100n,E=8n*r3p-Q+H;
 const margin2=6n*p-E-2n*j-4n*r4;
 if(margin2<=500000n)throw Error([h,H,margin2].map(String));
 if(margin2<best)best=margin2;n++;
}
console.log({n,twiceMinimumScaled:String(best)});

})();
