// Constant D, B4 nonzero: remaining three- and four-root strip checks.
// Use the reciprocal/cubic shear bound of check_4005_new_cap_jet_shears.js
// at r=.150-1.04(h-.157562); all eight relative sublevels and slope
// neighborhoods are deleted once per first-block component. Small E
// and fewer roots use the elementary one-/two-pole or root-free counts.
// With four small roots the limiting jets are W7=-4U4 and W8=25D+5U4,
// where U4 in these two formulas denotes the free coefficient of B_4,
// not the Taylor coefficient of U. Thus max(|W7|,|W8|) is comparable to M, giving
// E<=8(r+.00002)-v. The derivative bounds use r but the determinants
// pay the actual stage z. With three roots no eighth-jet assertion is
// made. Use a=0 as a bookkeeping fourth root at fixed distance, and
// the genuine eight-column linear raw stop (no assumption on A6).
// At s<=.1159 in the three-root branch, R=.116 is zero-free and the
// power-column inequalities hold from E<=3r. For possible power-column
// modes one can force sheared x-degree six by choosing the rounded
// quadratic coefficient at either of two adjacent integers: at most
// one cancels A6+B4*c2. The extra O(1) rounding has the same cost.
// These are partial strip proofs below .1578, not a moment transfer.
;(()=>{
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
 const p=4*h/3+.00053-pUp/Q,v=1-h,E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],T=2*z-p-e,q=f?v+E-7*r0:a;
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
 const q=12000n*BigInt(Q),m=12n*12000n,e=240n*12000n,kap=6360n*12000n;
 const [h,z,...S]=X.map(t=>6000n*BigInt(2*t)),s=S[0],a=S[3],p=4n*h/3n+kap-BigInt(pUp)*12000n,v=q-h;
 const E=S.reduce((a,b)=>a+b,0n),[R0,S0]=rForm.map(BigInt),r0=12000n*(R0+24n)-S0*(h-12000n*1890744n)/100n,s7=f?v+E-7n*r0:a;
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
 const p=4*h/3+.00053-pUp/Q,v=1-h,b0=1-2*(lowBound===0?4*h/3+.00053-pDown/Q:lowBound===1?1-5*h-.001579:.20375+3.25*(h-.15925)),E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],qe=f?v+E-7*r0:a;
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
 const Scale=12000n,Qe=12000000n*Scale,m=12n*Scale,e=240n*Scale,kap=6360n*Scale;
 const [h,z,...S]=X.map(t=>6000n*BigInt(2*t)),s=S[0],a=S[3],p=4n*h/3n+kap-BigInt(pUp)*12000n,v=Qe-h,b0=Qe-2n*(lowBound===0?4n*h/3n+kap-BigInt(pDown)*Scale:lowBound===1?Qe-5n*h-18948n*Scale:2445000n*Scale+13n*(h-1911000n*Scale)/4n),E=S.reduce((a,b)=>a+b,0n);
 const [R0,S0]=rForm.map(BigInt),r0=Scale*(R0+24n)-S0*(h-Scale*1890744n)/100n,qe=f?v+E-7n*r0:a;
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
function eqs([R,S],sep,typ){
 const H0=1890744;
 let ret=[
 [[1,-1,0,0,0,0],12],
 [[-34,48,0,0,0,0],3*Q+21*(6360-pUp)+48*12],
 [[0,-1,1,0,0,0],0],
 [[0,0,-1,0,0,0],-1390800],
 [[S,0,100,0,0,0],100*R+S*H0],
 [[0,0,2,-1,-1,1],0], // a >= 0
 [[0,0,-4,3,1,1],0], // w <= u
 [[-4,6,-3,0,0,0],3*(6360+480-pUp)],
 [[0,0,-2,1,1,-1],0], // a=0 with the opposite inequality above
 ];
 // p lower bound <= p upper bound.
 ret.push([[-19,0,0,0,0,0],3*(6360+18948-pUp-Q)]);
 // No primitive-height assumption in this branch.
 return ret.map(([a,b])=>[a.map(BigInt),BigInt(b)]);
}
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
 for(const sep of [false])for(const typ of isTight?[-1]:[0,1,2,3,4,5,6,7]){
  stack.push([[1890744,1890732,0,0,2580000,sep?1200:0],[1893600,2100000,R,R,5600000,sep?R:1200],0,cs.length]);
  if(lowBound===1)stack.at(-1)[1][0]=1909560;
  if(lowBound===2)stack.at(-1)[0][0]=1909560;
  cs.push(eqs([R,S],sep,typ));
 }
 while(stack.length){
  if(++visits>limit){fail='visit limit';break;}
  const [lo,hi,d,kind]=stack.pop();depth=max(depth,d);
  if(!tighten(lo,hi,cs[kind])){dead++;continue;}
  const [h,z,...r]=roots(lo.map((x,i)=>(x+hi[i])/2)).map(x=>x/Q),q=(R+24)/Q-S/100*(h-1890744/Q);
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

console.log(run(1800000,104,true,50000,0,42000,0));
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
 const p=4*h/3+.00053,v=1-h,E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],T=2*z-p-e,rj=0.15002-1.04*(h-.157562),q=v+E-7*rj;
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
 const q=1200n*BigInt(Q),m=12n*1200n,e=1200n*1200n,kap=6360n*1200n;
 const [h,z,...S]=X.map(t=>600n*BigInt(2*t)),s=S[0],a=S[3],p=4n*h/3n+kap,v=q-h;
 const E=S.reduce((a,b)=>a+b,0n),rj=1800240n*1200n-26n*(h-1890744n*1200n)/25n,s7=v+E-7n*rj;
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
 [[-34,48,0,0,0,0],3*Q+21*6360+48*12],
 [[0,-1,1,0,0,0],0],
 [[26,0,25,0,0,0],94159344],
 [[183,0,0,0,25,0],200*1800240+208*1890744-25*Q], // s <= r1(h)
 [[0,0,-1,1,0,0],0],
 [[0,0,1,1,-1,1],0],
 [[0,0,-1,-3,1,1],0],
 [[-4,6,-3,0,0,0],3*(6360+2400)],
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
 let stack=[[[1890744,1890732,0,0,2580000,0],[1893600,2100000,2100000,2100000,4380000,2100000],0]];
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

for(const H of [1890744n,1893600n]){
 const q=48n*BigInt(Q),h=48n*H,m=576n,v=q-h,p=64n*H+305280n,e=57600n;
 const top=(3n*q+7n*p-2n*v)/16n+m;
 if(!(48n*2100000n>=top&&4n*top<v&&v<5n*top))throw Error("raw stop");
 for(const z of [h-m,top]){
  const R=2n*z-p-e,E=4n*(R-e);
  if(!(R<z&&8n*R-2n*E-7n*m>0n&&v-E-7n*(z-R)-7n*m>0n))throw Error("root-free endpoint");
 }
}
const result=run();
if(result.fail||result.leaves===0)throw Error(JSON.stringify(result));
console.log(result);

})();
