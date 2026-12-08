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

const Q=12000000,mu=.000001,e=.00001,min=Math.min,max=Math.max;
function models(h,z,S,r0,f){
 const p=197*h/150+.000001,v=1-h,E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],T=2*z-p-e,q=f?v+E-7*r0:a;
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

function checkExact(X,rForm,k,K,f){
 const q=12000n*BigInt(Q),m=12n*12000n,e=120n*12000n,kap=12n*12000n;
 const [h,z,...S]=X.map(t=>6000n*BigInt(2*t)),s=S[0],a=S[3],p=197n*h/150n+kap,v=q-h;
 const E=S.reduce((a,b)=>a+b,0n),[R0,S0]=rForm.map(BigInt),r0=12000n*(R0+24n)-S0*(h-12000n*1918920n)/100n,s7=f?v+E-7n*r0:a;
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


const roots=([h,s,g,E,d])=>{let u=s-g;return [h,h-12,s,u,(E-s-u+d)/2,(E-s-u-d)/2]};
function coeffs([R,S],separated,which){
 const H0=1918920;
 let result=[
  [[S,100,0,0,0],100*R+S*H0],
  [[52,-75,0,0,0],75*(12+600+1200)], // s >= 2(h-mu)-p*-2e
  [[0,2,-1,-1,1],0], // a>=0
  [[0,-4,3,1,1],0], // w<=u
  [[8*S-100,0,0,100,0],800*(R+24)+8*S*H0-100*Q],
 ];
 if(!separated)result.push([[0,0,0,0,1],120]);
 else result.push([[14*S-200,200,-100,100,100],1400*(R+24)+14*S*H0-200*Q]);
 const d=1200,H=1918920;
 if(which===0)result.push([[0,4,-3,-1,-1],2*d]);
 if(which===1)result.push([[0,-2,1,1,0],d]);
 if(which===2)result.push([[14*S-200,200,-100,100,0],100*d-200*Q+1400*(R+24)+14*S*H]);
 if(which===3)result.push([[6*S-100,200,-100,0,0],100*d-100*Q+600*(R+24)+6*S*H]);
 return result;
}
function tighten(lo,hi,coeff){
 for(let iter=0;iter<4;iter++){let changed=false;
  for(const [A,C] of coeff){
   let low=0;for(let i=0;i<5;i++)low+=A[i]*(A[i]>0?lo[i]:hi[i]);
   if(low>C)return false;
   for(let i=0;i<5;i++)if(A[i]>0){const u=lo[i]+Math.ceil((C-low)/A[i]);if(u<hi[i]){hi[i]=u;changed=true;}}
   else if(A[i]<0){const u=hi[i]+Math.floor((C-low)/A[i]);if(u>lo[i]){lo[i]=u;changed=true;}}
  } if(!changed)break;
 }return true;
}
function run(R,S,limit){let visits=0,dead=0,leaves=0,depth=0,method=[0,0,0,0],fail=null,cornerChecks=0;
 const stack=[0,1,2,3,4,5,6,7].map(kind=>[kind%2,kind].map(Number)).map(([i,kind])=>[[1918920,0,0,2580000,i?120:0],[1950000,R,1800000,5400000,i?1800000:120],0,kind]);
 const C=[0,1,2,3,4,5,6,7].map(i=>coeffs([R,S],i%2,Math.floor(i/2)));
 while(stack.length){
  if(++visits>limit){fail='visit limit';break;}
  const [lo,hi,d,kind]=stack.pop();depth=max(depth,d);
  if(!tighten(lo,hi,C[kind])){dead++;continue;}
  const [h,z,...r]=roots(lo.map((x,i)=>(x+hi[i])/2)).map(x=>x/Q);
  const q=(R+24)/Q-S/100*(h-1918920/Q);
  const list=[...models(h,z,r,q,0).map(a=>[...a,0]),...models(h,z,r,q,1).map(a=>[...a,1])].sort((a,b)=>b[0]-a[0]);
  let found=false;
  for(const [score,k,K,f] of list){
   if(score<=0)continue;let pass=true;
   for(let c=0;c<32;c++){const T=lo.map((x,i)=>c>>i&1?hi[i]:x);cornerChecks++;if(!checkExact(roots(T),[R,S],k,K,f)){pass=false;break;}}
   if(pass){found=true;leaves++;method[k]++;break;}
  }
  if(found)continue;
  let j=0;const weight=[3,3,2,1,2];
  for(let i=1;i<5;i++)if((hi[i]-lo[i])*weight[i]>(hi[j]-lo[j])*weight[j])j=i;
  const mid=Math.floor((lo[j]+hi[j])/2);
  if(mid<=lo[j]||mid>=hi[j]){fail={lo,hi,list};break;}
  const a=lo.slice(),b=hi.slice();a[j]=mid;b[j]=mid;
  stack.push([a,hi,d+1,kind],[lo,b,d+1,kind]);
 }
 return {visits,dead,leaves,depth,method,fail,cornerChecks};
}

const receipt=run(1914120,47,4000);if(receipt.fail||receipt.leaves!==314)throw Error(JSON.stringify(receipt));console.log(receipt);
