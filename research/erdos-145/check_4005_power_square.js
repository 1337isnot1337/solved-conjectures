// Erdős dot 2, #145. Widened constant-D square-sextic contour replay.
// Use r4=.1585-.58(h-.15789), replacing the earlier .1587 envelope;
// the re-tuned quartic rectangular accuracy below certifies it.
// Use the actual Case 2 p strip and the regenerated chord bound.
// For bundled power columns choose the large contour R by blending a
// piecewise affine lower radius with the last retained pole exponent.
// For J0 use a fixed affine constituent of that lower radius and the
// same blend, a conservative upper ordinate cost on each box. This
// preserves the concavity used by exact vertex and simplex tests.
// Covers the 4.005 draft square-sextic inputs only.
// Widened constant-D power-column and old cofactor-linear covers at 4.003.
// Same stage and pole flag lemmas as cap-630-sheared-power-determinant.md.
// The p bands use the enclosure 1-5h-.001627 <= p <= 4h/3+.000543.
// The primitive degree-six height also gives p >= 3.25h-.3138125.
// "tight" means no reverse type restrictions: direct quintic and nonsquare
// sextic, or the eligible square sextics after deleting the r6 sublevels.
// In weak square sextics the type complement is checked with r4.
// The stronger cubic penalties by p-ceiling offsets are:
// .0004 always, .0028 above offset .0025, .0075 above .003,
// .010 above .004, .014 above .005. The dual budgets use the slightly
// smaller offsets .00249,.00299,.00399,.00499 relative to the actual line.
// Every accepted box uses exact affine pruning and exact simplex tests.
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
 const p=4010*h/3000+.000001-pUp/Q,v=1-h,E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],T=2*z-p-e,q=f?v+E-7*r0:a;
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
 const [h,z,...S]=X.map(t=>6000n*BigInt(2*t)),s=S[0],a=S[3],p=4010n*h/3000n+12n*12000n-BigInt(pUp)*12000n,v=q-h;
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
 const p=4010*h/3000+.000001-pUp/Q,v=1-h,b0=1-2*(bl===0?4010*h/3000+.000001-pDown/Q:bl===1?1-5.010*h-.000001:.20375+3.25*(h-.15925)),E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],qe=f?v+E-7*r0:a;
 const W=(r,n)=>min(v+E-n*(r0-r),n===6?min(7*r+qe,8*r):(n+1)*r);
 const J=(r,d)=>max(2*(p-r),b0-3*r,b0-d,0), ord=r=>[6,7,8].reduce((j,i)=>W(r,i)>W(r,j)?i:j);
 let T=s+e,order=ord(T),wt=W(T,order),out=[[min(z-T,r0-T,wt-2*E,6*(z-T)-max(2*(p-T),b0-3*T,b0+E-wt,0)),0,[[0,0,order,order]]]];
 for(let k=1;k<=3;k++){
  const b=S.slice(k).reduce((a,b)=>a+b,0),Rlow=S[k]+e;
  let C0=[Rlow];
  if(k<3)C0.push((6*r0-v-E+2*b)/(6-2*k)+e,(2*b-qe+6*mu)/(7-2*k)+e,(2*b+6*mu)/(8-2*k)+e);
  if(k===3){C0.push(2*a-qe+e);if(v+E-6*r0-2*a<=0)continue;}
  const R0=max(...C0),act=C0.indexOf(R0);
  if(R0>=S[k-1])continue;
  for(const bln of [0,1,2,3,4,6,8]){
  const R=R0+(S[k-1]-R0)*bln/10;
  const Ra=C0[act]+(S[k-1]-C0[act])*bln/10;
  for(let mask=0;mask<(1<<(k-1));mask++){
   if(Array.from({length:k-1},(_,i)=>i).some(i=>(mask>>i&1)&&S[i]-S[i+1]<=e))continue;
   let l=0,K=[],B=[],Jv=[],r=[],C=[];
   const d=i=>i*S[i]+S.slice(i).reduce((a,b)=>a+b,0);
   for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){
    const K0=ord(S[l]),K1=ord(S[i]);
    K.push([l,i,K0,K1]);B.push(min(W(S[l],K0)-2*d(l),W(S[i],K1)-2*d(i))-8*mu);
    Jv.push(J(S[i],d(i)));r.push(S[l]);C.push(i-l+1);l=i+1;
   }
   K[0].push(bln,act);
   const J0=J(Ra,k*Ra+b),F=6*(z-R)-J0,L=r.map(t=>12*(R-t));
   const A=r.map((t,i)=>r.map((u,j)=>i===j?12*(t-R)+2*(J0-Jv[i])+6*B[i]/C[i]:12*(min(t,u)-R)+2*(J0-max(Jv[i],Jv[j]))));
   out.push([min(S[k-1]-R,...B,simplex(F,L,A)),k,K]);
  }
  }
 }
 return out;
}
function newExact(X,rForm,k,K,f,bl){
 const Scale=12000n,Qe=12000000n*Scale,m=12n*Scale,e=240n*Scale,kap=6516n*Scale;
 const [h,z,...S]=X.map(t=>6000n*BigInt(2*t)),s=S[0],a=S[3],p=4010n*h/3000n+12n*12000n-BigInt(pUp)*12000n,v=Qe-h,b0=Qe-2n*(bl===0?4010n*h/3000n+12n*Scale-BigInt(pDown)*Scale:bl===1?Qe-5010n*h/1000n-12n*Scale:2445000n*Scale+13n*(h-1911000n*Scale)/4n),E=S.reduce((a,b)=>a+b,0n);
 const [R0,S0]=rForm.map(BigInt),r0=Scale*(R0+24n)-S0*(h-Scale*1894680n)/100n,qe=f?v+E-7n*r0:a;
 const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
 const W=(r,n)=>min(v+E-n*(r0-r),n===6n?min(7n*r+qe,8n*r):(n+1n)*r);
 const J=(r,d)=>max(2n*(p-r),b0-3n*r,b0-d,0n);
 if(!k){const T=s+e,wt=W(T,BigInt(K[0][2]));return min(z-T,r0-T,wt-2n*E,6n*(z-T)-max(2n*(p-T),b0-3n*T,b0+E-wt,0n))>0n;}
 const k0=BigInt(k), b=S.slice(k).reduce((a,b)=>a+b,0n),Rlow=S[k]+e;
 let C0=[Rlow];
 if(k<3)C0.push((6n*r0-v-E+2n*b)/(6n-2n*k0)+e,(2n*b-qe+6n*m)/(7n-2n*k0)+e,(2n*b+6n*m)/(8n-2n*k0)+e);
 if(k===3){C0.push(2n*a-qe+e);if(v+E-6n*r0-2n*a<=0n)return false;}
 const bld=BigInt(K[0][4]),a0=C0[K[0][5]],RR0=max(...C0);
 const R=((10n-bld)*RR0+bld*S[k-1])/10n,Ra=((10n-bld)*a0+bld*S[k-1])/10n;
 if(S[k-1]<=R)return false;
 const B=[],Jv=[],C=[],r=[];
 for(const [l,u,K0,K1] of K){
  if(l>0&&S[l-1]-S[l]<=e)return false;
  const d=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n);
  const beta=min(W(S[l],BigInt(K0))-2n*d(l),W(S[u],BigInt(K1))-2n*d(u))-8n*m;
  if(beta<=0n)return false;
  B.push(beta);Jv.push(J(S[u],d(u)));C.push(BigInt(u-l+1));r.push(S[l]);
 }
 const J0=J(Ra,k0*Ra+b),F=6n*(z-R)-J0,L=r.map(t=>12n*(R-t));
 const A=r.map((t,i)=>r.map((u,j)=>i===j?12n*(t-R)+2n*(J0-Jv[i])+6n*B[i]/C[i]:12n*(min(t,u)-R)+2n*(J0-max(Jv[i],Jv[j]))));
 return onSimplex(F,L,A);
}

const Q=12000000;
function roots([h,z,s,g,E,d]){const u=s-g;return [h,z,s,u,(E-s-u+d)/2,(E-s-u-d)/2];}
function eqs([R,S],sep,typ){
 const H0=1894680;
 let ret=[
 [[1,-1,0,0,0,0],12],
 [[-1202,3400,0,0,0,0],100*(4*Q+6*(12-pUp)+34*12)],
 [[0,-1,1,0,0,0],0],
 [[0,0,-1,0,0,0],-1390800],
 [[S,0,100,0,0,0],100*R+S*H0],
 [[0,0,2,-1,-1,1],0], // a >= 0
 [[0,0,-4,3,1,1],0], // w <= u
 [[-4010,6000,-3000,0,0,0],3000*(12+480-pUp)],
 [[8*S-100,0,0,0,100,0],800*(R+24)+8*S*H0-100*Q],
 ];
 if(sep)ret.push([[14*S-200,0,200,-100,100,100],1400*(R+24)+14*S*H0-200*Q]);
 else ret.push([[0,0,0,0,0,1],1200]);
 const d=600; // 0.00005, includes clipping slack
 if(!useTight){
  if(typ===0)ret.push([[0,0,4,-3,-1,-1],2*d]); // u-w <= d
  if(typ===1)ret.push([[0,0,-2,1,1,0],d]); // w+a <= d
  if(typ===2)ret.push([[14*S-200,0,200,-100,100,0],2*100*d-200*Q+1400*(R+24)+14*S*H0]); // 2q7 <= w+a+2*d
  if(typ===3)ret.push([[6*S-100,0,200,-100,0,0],100*d-100*Q+600*(R+24)+6*S*H0]); // q6 <= w+a+d
  if(typ>=4){
   const [m,D,L]=lowBound===0?[4010n,3000n,BigInt(12-pDown)]:lowBound===1?[-5010n,1000n,11999988n]:[13n,4n,-3765750n];
   const [x,y]=chordNodes[typ-4],[x2,y2]=chordNodes[typ-3];
   const g=x2-x,k=y2-y,den=1000n*D*g;
   const tm=1000n*k*m+169n*D*g,tc=(1000n*(y*g+k*(L-x))-169n*1890744n*g)*D;
   const A=6n*(m*den/D+85n*den/100n)-12n*den+12n*tm;
   const C=(BigInt(2*d)+6n*(1831800n+85n*BigInt(H0)/100n)-6n*L-BigInt(pUp>=60000?336000:pUp>=48000?240000:pUp>=36000?180000:pUp>=30000?67200:9600))*den-12n*tc;
   ret.push([[A,0n,2n*den,-den,-den,0n],C]);
   ret.push([[m,0n,0n,0n,0n,0n],D*(x2-L)]);
   ret.push([[-m,0n,0n,0n,0n,0n],D*(L-x)]);
  }
 }
 // p lower bound <= p upper bound.
 ret.push([[-19040,0,0,0,0,0],3000*(24-pUp-Q)]);
 ret.push([[5740,0,0,0,0,0],3000*(12-pUp+3765750)]);
 return ret.map(([a,b])=>[a.map(BigInt),BigInt(b)]);
}
const chordNodes=[[2430000n,1716268n],[2472000n,1725392n],[2508000n,1732656n],[2544000n,1739408n],[2604000n,1749522n]];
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
 for(const sep of [false,true])for(const typ of isTight?[-1]:[0,1,2,3,4,5,6,7]){
  stack.push([[1890744,1890732,0,0,2580000,sep?1200:0],[1950960,2136000,R,R,5600000,sep?R:1200],0,cs.length]);
  if(lowBound===1)stack.at(-1)[1][0]=1909560;
  if(lowBound===2)stack.at(-1)[0][0]=1909560;
  cs.push(eqs([R,S],sep,typ));
 }
 while(stack.length){
  if(++visits>limit){fail='visit limit';break;}
  const [lo,hi,d,kind]=stack.pop();depth=max(depth,d);
  if(!tighten(lo,hi,cs[kind])){dead++;continue;}
  const [h,z,...r]=roots(lo.map((x,i)=>(x+hi[i])/2)).map(x=>x/Q),q=(R+24)/Q-S/100*(h-1894680/Q);
  const lows=[4010*h/3000+.000001-pDown/Q,1-5.010*h-.000001,.20375+3.25*(h-.15925)],bl=lowBound===0?lows.indexOf(Math.max(...lows)):lowBound;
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


const broad=[[0,42000,0],[42000,0,1],[42000,0,2]],fine=[[0,12000,0],[12000,24000,0],[24000,30000,0],[30000,36000,0],[36000,48000,0],[48000,60000,0],[60000,72000,0],[72000,84000,0],[84000,0,1],[84000,0,2]];
for(const [name,R,S,tight,bands] of [
 ["squareWeak",1902000,58,false,fine],["squareEligible",1831800,85,true,fine]]){
 let leaves=0,corners=0;
 for(const [up,dn,lb] of bands){
  const x=run(R,S,tight,30000,up,dn,lb);
  if(x.fail)throw Error(JSON.stringify({name,up,dn,lb,...x}));
  leaves+=x.leaves;corners+=x.cornerChecks;
 }
 console.log({name,leaves,corners});
}

// Check floor values at the affine chord nodes and the lower h slope.
;(()=>{
const Q=12000000n,H=1890744n;
for(const [p,t] of chordNodes){
 const f=p*(Q-2n*p),v=Q-H;
 if(!(t*v<=f&&f<(t+1n)*v&&1000n*f>169n*v*v))throw Error("widened chord");
}
const [l,u]=[chordNodes[0][0],chordNodes.at(-1)[0]];
const into=(p,d)=>{if(!(l*d<=p && p<=u*d))throw Error("p-lower within chord family");};
for(const h of [H,1950960n])for(const off of [12000n,84000n])into(4010n*h+3000n*(12n-off),3000n);
for(const h of [H,1909560n])into(1000n*(Q-12n)-5010n*h,1000n);
for(const h of [1909560n,1950960n])into(13n*h-4n*3765750n,4n);
})();

;(()=>{
// Widened order 4.005. The degree-four option uses an extra linear-error
// coordinate when the square-box budgets fail. Then j_R<a controls all
// three lower-coefficient errors without rounding any except the intercept.
// The surviving dual vector has zero coefficient on the added coordinate;
// its section covolume is O(X^(1+4p-10r-3j_R-k)). In the integer rectangle
// (x,Z) of exponents (a,j_R), degree at least four and constant coefficient
// of Z^2 imply a monomial x^4 or x^3 Z or a still larger weighted term.
// The Heath-Brown unequal-box exponent is at most a*j_R/(3a+j_R).
// This improves the radius cost near the bottom compared with forcing j>=a.
// For the six-degree-eligible square-leading branch see the separate budgets.
// Exact exponent checks for quartic-target dual shears on constant-D components.
"use strict";
const Q=1000000000n,H0=157562000n,H1=162580000n,P0=205000000n;
const ceil=(x,d)=>(x+d-1n)/d,min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
const tnum=p=>p*(Q-2n*p);
for(const [m,R,S] of [[4n,158500000n,58n]]){
 let count=0,least=Q,rects=0;
 for(let h=H0;h<H1;h+=10000n){
  const H=min(h+10000n,H1),Pmax=ceil(4010n*H,3000n)+1000n,rlo=(100n*R-S*(H-157890000n))/100n,rhi=ceil(100n*R-S*(h-157890000n),100n);
  for(let p=Q-ceil(5010n*H,1000n)-1000n;p<Pmax;p+=20000n){
   const P=min(p+20000n,Pmax),tlo=tnum(p)/(Q-h)+100n,thi=ceil(tnum(P),Q-H)+100n;
   const glo=h-thi,ghi=H-tlo,alo=p-rhi,ahi=P-rlo;
   const jlo=m*glo-(m===4n?230000n:30000n),jhi=m*ghi-(m===4n?230000n:30000n),klo=8n*glo-30000n,khi=8n*ghi-30000n;
   const margins={
    A:alo,cubicRounding:jlo-ahi,quarticRounding:klo-ahi,cubicDenominator:jlo-(Q-2n*p-4n*rlo),reciprocal:6n*p-Q,
    quarticTail:klo-4n*P+5n*rlo,quarticStrip:klo-4n*P-H+Q,
    dualSection:2n*jlo+klo-(Q+3n*P-9n*rlo),cubicStrip:Q-H-4n*rhi};
   if(klo>=3n*ahi && klo>Q-2n*p-4n*rlo){/* round all coefficients after pinning the fourth */}
   else if(jlo>=2n*ahi && 2n*jlo>3n*ahi+(Q-2n*p-4n*rlo)){/* round quadratic, approximate cubic alone */}
   else if(2n*alo-jhi+180000n>0n && 4n*alo-khi>0n && margins.dualSection>360000n && margins.cubicRounding>180000n && margins.cubicDenominator>180000n){/* tighten j in the three-dimensional fallback */}
   else if(m===4n){
     const jl=min(4n*glo-260000n,alo-10000n),jh=min(4n*ghi-260000n,ahi-10000n);
     if(!(jl>0n&&jl>Q-2n*p-4n*rlo&&4n*alo>khi&&
          3n*jl+klo>Q+4n*P-10n*rlo&&ahi*jh<glo*(3n*ahi+jh)&&
          margins.A>0n&&margins.quarticRounding>0n&&margins.reciprocal>0n&&margins.quarticTail>0n&&margins.quarticStrip>0n&&margins.cubicStrip>0n))
       throw Error("no rectangular shear "+[h,H,p,P,jl,jh,3n*jl+klo-(Q+4n*P-10n*rlo),ahi*jh-glo*(3n*ahi+jh)]);
     count++;rects++;continue;
   }
   else throw Error('no shear at '+[m,h,H,p,P,2n*alo-jhi,4n*alo-khi].map(String));
   for(const [key,v] of Object.entries(margins)){if(v<=0n)throw Error(key+" "+[m,h,H,p,P,v].map(String));least=min(least,v);}
   count++;
  }
 }
 console.log({degree:Number(m),count,rects,minimumScaled:String(least)});
}

})();
