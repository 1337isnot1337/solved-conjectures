// Erdős dot 2, #145. Complete draft strip count for five nearby roots
// in the new B4!=0 genuinely linear-D branch at comparison 4.005.
// The ordinary degree-five unequal-box fit gives r5=.15385 at h0=.157562.
// The degree-six eligible count gives r6=.15140; slopes are -1.04 in h.
// Use r'=r+.00002, delete the nine relative derivative sublevels and
// the slope-root neighborhoods once per original fixed component.
//
// Write s>=u>=w>=a>=b and B2=a+b, B3=w+a+b. With five roots the
// seventh/eighth jet matrix gives E<=8r5'-v after deletion. The
// U2-dominant sector in check_4005_linear_cancellation.js uses
// E>=.344, u-w>.0001, and B2-w>.0001 to force degree six.
// A complementary U3-squared-dominant sector uses E>=.344 and w-B2>.0001:
// then w-a>.0001, and the unique outer pair gives |U3|~M X^(-B2).
// Under C7 cancellation, D0=(2/5)D1+o(M), and
// eps3=-5U3/(4D1)+o(X^(-B2)) since q7>B2 and U2 is smaller.
// Therefore eps3*U3+D0*eps3^2 is asymptotic to
// (5/(16D1^2))*(5D0-4D1)*U3^2 with nonzero coefficient in units 1/M.
// It dominates U2, W6 and B4*eps2 since 2B2<B3 and q6,tau>B3.
// This forces C6!=0 even in the case C7=0. The comparisons valid
// at the older (wider) r5=.15430 in that note also hold here.
// For both eligible types choose an eligible center per counting
// interval, apply r6, and remove the eligible points near slope roots
// and in the nine relative derivative sublevels. This leaves E<=8r6'-v.
//
// Thus the weak box cover only needs the union of E<=.344,
// u-w<=.0001, and |B2-w|<=.0001. The strong r6 check covers all of
// its smaller box. For E<.215 the earlier one/pair or simple root-free
// arguments apply. For s<=.1159 the R=.116 root-free radius suffices;
// u<=.08 or B3<=.04 uses the existing smaller-pole modes.
//
// Analytic flags: choose the nearest k<=4 roots and a large circle
// separating retained from excluded. For interpolation order K>=2k,
// enforce W/U^2 small by data and (K+1)-st tail exponents. The case
// K=2k uses the explicit strict data inequality. The J0 ordinate
// bound uses one fixed affine lower candidate for the max defining R;
// monotonicity makes that choice conservative and preserves concavity.
// For fixed flag choices the margin is concave in all box coordinates,
// so positivity follows from exact rational tests on all corners.
// Degree sums in the determinant use true z, and their savings are
// increasing in z. Freeze z=h-1e-6 since s<=r<h-1e-6 here.
//
// Allowing a linear D does not introduce any extra poles in the
// power-column proof. With a formal parameter y put
// e(y)=-2yW/[U(1+sqrt(1-4DyW/U^2))]; if |W|/M<<X^(-2d(t)-beta),
// use a y-circle of radius c X^beta to bound Q0*e by X^(b-d(t)).
// Thus each coefficient of y^n in Z^j has cost j J(t)-n beta.
// Its possible denominators are powers of U of order at most 2n-1;
// D has no inverse, so zeros of D are harmless. For the quadratic
// rounding shear in these power columns choose c2 from adjacent
// integers to avoid canceling A6+B4*c2, which keeps x-degree six.
// These are strip counts, not a 4.005 moment transfer or a full proof.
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


const Q=12000000,H0=1890744,H1=1893600,delta=24,mu=12,pPad=6360;
let RB=1846200,RP=1846440;
const min=Math.min,max=Math.max;
const b0=1-2*(1-5*H1/Q-.001579);
const pMax=h=>4*h/3+.00053,rPrime=h=>RP/Q-1.04*(h-H0/Q);
const roots=(x)=>x;
function models(h,z,S){
 const v=1-h,p=pMax(h),E=S.reduce((a,b)=>a+b),rj=rPrime(h),J=(t,d)=>max(2*(p-t),b0-3*t,b0-d,0);
 const W=(t,K)=>min(v+E-K*(rj-t),(K+1)*t);
 const ord=t=>[6,7,8,9].reduce((i,j)=>W(t,j)>W(t,i)?j:i);
 const t=S[0]+delta/Q,Kfree=ord(t),w0=W(t,Kfree);
 let out=[[min(z-t,rj-t,w0-2*E,6*(z-t)-max(2*(p-t),b0-3*t,b0+E-w0,0)),0,Kfree,0,[],1]];
 for(let k=1;k<=Math.min(S.length,4);k++){
  const b=S.slice(k).reduce((a,b)=>a+b,0), base=(S[k]??0)+delta/Q;
  for(let K=max(6,2*k);K<=9;K++){
   if(K===2*k&&v+E-K*rj-2*b<=0)continue;
   const C=[base,(K===2*k?0:(K*rj-v-E+2*b)/(K-2*k)+delta/Q),2*b/(K+1-2*k)+delta/Q];
   const R=max(...C);
   if(R>=S[k-1])continue;
   const active=C.indexOf(R),J0=J(C[active],k*C[active]+b);
   for(let mask=0;mask<(1<<(k-1));mask++){
    if(Array.from({length:k-1},(_,i)=>i).some(i=>(mask>>i&1)&&S[i]-S[i+1]<=delta/Q))continue;
    let l=0,flags=[],B=[],Jv=[],Jold=[],r=[],N=[];
    const d=i=>i*S[i]+S.slice(i).reduce((a,b)=>a+b,0),c=i=>i*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0);
    for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){
     const ka=ord(S[l]),kb=ord(S[i]),beta=min(W(S[l],ka)-2*d(l),W(S[i],kb)-2*d(i))-.8*mu/Q;
     flags.push([l,i,ka,kb]);B.push(beta);Jv.push(J(S[i],d(i)));Jold.push(c(i)/k+beta/(2*k));r.push(S[l]);N.push(i-l+1);l=i+1;
    }
    if(min(...B)<=0)continue;
    {const F=6*(z-R)-J0,L=r.map(t=>12*(R-t));
     const A=r.map((t,i)=>r.map((u,j)=>i===j?12*(t-R)+2*(J0-Jv[i])+6*B[i]/N[i]:12*(min(t,u)-R)+2*(J0-max(Jv[i],Jv[j]))));
     out.push([min(S[k-1]-R,...B,simplex(F,L,A)),k,K,active,flags,1]);}
    if(min(...Jold)>R){const F=2*z-p-R,L=r.map(t=>2*(R-t));
     const A=r.map((t,i)=>r.map((u,j)=>i===j?t+Jold[i]+B[i]/(2*N[i])-2*R:min(t,u)+min(Jold[i],Jold[j])-2*R));
     out.push([min(S[k-1]-R,...B,min(...Jold)-R,simplex(F,L,A)),k,K,active,flags,0]);}
   }
  }
 }
 return out.sort((a,b)=>b[0]-a[0]);
}
function exact(X,k,K,active,flags,power){
 const scale=252000n,qe=BigInt(Q)*scale,m=12n*scale,e=24n*scale;
 const [h,z,...S]=X.map(x=>BigInt(2*x)*scale/2n),p=4n*h/3n+6360n*scale,v=qe-h;
 const E=S.reduce((a,b)=>a+b,0n),rj=BigInt(RP)*scale-26n*(h-1890744n*scale)/25n;
 const b0=qe-2n*(qe-5n*1893600n*scale-18948n*scale);
 const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
 const W=(t,K)=>min(v+E-K*(rj-t),(K+1n)*t),J=(t,d)=>max(2n*(p-t),b0-3n*t,b0-d,0n);
 if(!k){const t=S[0]+e,w=W(t,BigInt(K));return min(z-t,rj-t,w-2n*E,6n*(z-t)-max(2n*(p-t),b0-3n*t,b0+E-w,0n))>0n;}
 const k0=BigInt(k),K0=BigInt(K),B0=S.slice(k).reduce((a,b)=>a+b,0n);
 if(K===2*k&&v+E-K0*rj-2n*B0<=0n)return false;
 const C=[(S[k]??0n)+e,(K===2*k?0n:(K0*rj-v-E+2n*B0)/(K0-2n*k0)+e),2n*B0/(K0+1n-2n*k0)+e],R=max(...C);
 if(S[k-1]<=R)return false;
 const J0=J(C[active],k0*C[active]+B0),B=[],Jv=[],r=[],N=[];
 for(let [l,i,ka,kb] of flags){
  if(l>0&&S[l-1]-S[l]<=e)return false;
  const d=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n),c=i=>BigInt(i)*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0n);
  const beta=min(W(S[l],BigInt(ka))-2n*d(l),W(S[i],BigInt(kb))-2n*d(i))-8n*m/10n;
  if(beta<=0n)return false;
  B.push(beta);r.push(S[l]);N.push(BigInt(i-l+1));
  Jv.push(power?J(S[i],d(i)):24n*c(i)/k0+12n*beta/k0);
  if(!power&&Jv.at(-1)<=24n*R)return false;
 }
 if(power){
  const F=6n*(z-R)-J0,L=r.map(t=>12n*(R-t));
  const A=r.map((t,i)=>r.map((u,j)=>i===j?12n*(t-R)+2n*(J0-Jv[i])+6n*B[i]/N[i]:12n*(min(t,u)-R)+2n*(J0-max(Jv[i],Jv[j]))));
  return onSimplex(12n*F,L.map(x=>12n*x),A.map(row=>row.map(x=>12n*x)));
 }
 const F=24n*(2n*z-p-R),L=r.map(t=>48n*(R-t));
 const A=r.map((t,i)=>r.map((u,j)=>i===j?24n*t+Jv[i]+12n*B[i]/N[i]-48n*R:24n*min(t,u)+min(Jv[i],Jv[j])-48n*R));
 return onSimplex(F,L,A);
}

// Coordinates h,s,g=s-u,w,E,d=a-b. z is set to its minimal exponent
// h-mu, admissible because s<=r<h-mu and all flags are off stage width.
const coords=([h,s,g,w,E,d])=>{const t=E-2*s+g-w;return [h,h-mu,s,s-g,w,(t+d)/2,(t-d)/2];};
function constraints(kind){
 const ret=[
  [[104,100,0,0,0,0],100*RB+104*H0],
  [[0,-1,1,1,0,0],0], // w <= u
  [[0,2,-1,1,-1,1],0], // b>=0
  [[0,-2,1,-3,1,1],0], // a<=w
  [[732,0,0,0,100,0],800*RP+832*H0-100*Q], // E+v<=8r'
  [[0,-1,1,0,0,0],-960000], // u>=.08
  [[0,2,-1,0,-1,0],-480000], // W+a+b>=.04
 ];
 if(kind===0)ret.push([[0,0,0,0,1,0],4128000]); // E<=.344
 if(kind===1)ret.push([[0,1,-1,-1,0,0],1200]); // u-w<=.0001
 if(kind===2){ret.push([[0,-2,1,-2,1,0],1200]);ret.push([[0,2,-1,2,-1,0],1200]);} // |a+b-w|<=.0001
 return ret;
}
function tighten(lo,hi,coeff){
 for(let j=0;j<6;j++){
 let change=false;
 for(const [a,C] of coeff){
  let x=a.reduce((s,t,i)=>s+t*(t>0?lo[i]:hi[i]),0);
  if(x>C)return false;
  for(let i=0;i<6;i++)if(a[i]){
   const d=Math.ceil((C-x)/Math.abs(a[i]));
   if(a[i]>0&&lo[i]+d<hi[i]){hi[i]=lo[i]+d;change=true;}
   if(a[i]<0&&hi[i]-d>lo[i]){lo[i]=hi[i]-d;change=true;}
  }
 }
 if(!change)break;
 }
 return true;
}
function run(kind,strong,limit){
 RB=strong?1816800:1846200;RP=RB+240;
 let stack=[[[H0,1390800,0,0,2580000,0],[H1,RB,RB,RB,4800000,RB],0]],coeff=constraints(kind);
 let vis=0,dead=0,leaves=0,corners=0,depth=0,fail=null,types=[Array(6).fill(0),Array(6).fill(0)];
 while(stack.length){
  if(++vis>limit){fail="limit";break;}
  const [lo,hi,d]=stack.pop();depth=max(depth,d);
  if(!tighten(lo,hi,coeff)){dead++;continue;}
  const [h,z,...ss]=coords(lo.map((a,i)=>(a+hi[i])/2)).map(t=>t/Q);
  const candidates=models(h,z,ss);
  let ok=false;
  for(const [score,k,K,m,flags,power] of candidates){
   if(score<=0)continue;let accept=true;
   for(let c=0;c<64;c++){
    const a=lo.map((v,i)=>c>>i&1?hi[i]:v);corners++;
    if(!exact(coords(a),k,K,m,flags,power)){accept=false;break;}
   }
   if(accept){ok=true;leaves++;types[power][k]++;break;}
  }
  if(ok)continue;
  const W=[2,4,2,3,1,1],i=lo.reduce((j,v,k)=>(hi[k]-v)*W[k]>(hi[j]-lo[j])*W[j]?k:j,0),mid=Math.floor((lo[i]+hi[i])/2);
  if(mid<=lo[i]||mid>=hi[i]){fail={lo,hi,best:candidates.slice(0,2)};break;}
  const a=lo.slice(),b=hi.slice();a[i]=mid;b[i]=mid;
  stack.push([a,hi,d+1],[lo,b,d+1]);
 }
 return {kind,strong,vis,dead,leaves,corners,depth,types,fail};
}

for(const [kind,strong,want] of [[0,false,243],[1,false,380],[2,false,299],[-1,true,524]]){
 const x=run(kind,strong,35000);
 if(x.fail||x.leaves!==want)throw Error(JSON.stringify(x));
 console.log(x);
}
;(()=>{
 const q=36000000n,h0=5672232n,h1=5680800n,R=4176000n,mu=36n;
 const p=4n*h1/3n+19080n,v=q-h1,r=5539320n,E=8n*r-(q-h0);
 const F=6n*(h0-mu-R),w1=v-7n*(r-R),w2=8n*R-E;
 if(!(w1>E&&w2>E&&F>2n*(p-R)&&F>(10n*h1+113688n-q)-3n*R&&
   F>(10n*h1+113688n-q)-w1&&F>(10n*h1+113688n-q)-w2))
  throw Error("small-root disk");
})();
