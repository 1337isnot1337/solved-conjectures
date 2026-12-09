// Erdős dot 2, #145. Tune the two shear budgets for the 4.005 candidate.
// Supersedes the cubic radius and ordinary quartic precision in
// check_4005_constant_replays.js; its other replays stand unchanged.
// The cubic fit uses r3=.1633-.45(h-.15789), j=min(.03578+1.75(h-.15789),a-.00002).
// For degree four lower j by .0002 and keep r4=.1587-.58(h-.15789).
// These changes recover the quartic eligibility comparison without relaxing it.

;(()=>{
// disc3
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
 const r0=.163302-.45*(h-.15789);const p=4*h/3+.000543,v=1-h,E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],T=2*z-p-e,q=a;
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

function checkExact(X,k,K){
 const q=1200n*BigInt(Q),m=600n*1200n,e=1200n*1200n,kap=6516n*1200n;
 const [h,z,...S]=X.map(t=>600n*BigInt(2*t)),s=S[0],a=S[3],p=4n*h/3n+kap,v=q-h;
 const E=S.reduce((a,b)=>a+b,0n),s7=a,r0=1959624n*1200n-45n*(h-1894680n*1200n)/100n;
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

const roots=([h,z,s,u,E,d])=>[h,z,s,u,(E-s-u+d)/2,(E-s-u-d)/2];
const coeff=[
 [[1,-1,0,0,0,0],600],
 [[-12,34,0,0,0,0],4*Q+6*6516+34*600],
 [[0,-1,1,0,0,0],0],
 [[0,0,-1,1,0,0],0],
 [[0,0,1,1,-1,1],0],
 [[0,0,-1,-3,1,1],0],
 [[-4,6,-3,0,0,0],3*(6516+2400)],
 [[45,0,100,0,0,0],100*1959600+45*1894680],
 [[340,0,0,0,100,0],1200*1959624+540*1894680-200*Q+100*3600],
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
 let stack=[[[1890744,1890144,0,0,2580000,0],[1950960,2136000,2136000,2136000,6900000,2136000],0]];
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


const r=run(5000);
if(r.fail||r.leaves===0)throw Error(JSON.stringify(r));
// High regime: check affine endpoints using a scale divisible by 100, 12.
const D=1200n,Qe=12000000n*D,me=600n*D,eps=1200n*D;
for(const H of [1890744n,1950960n]){
 const h=H*D,v=Qe-h,p=4n*h/3n+6516n*D,rp=1959624n*D-45n*(h-1894680n*D)/100n;
 const T=2n*(h-me)-p-eps,E3=4n*(7n*rp-v+2n*me);
 if(!(12n*(T-me)>E3 && 24n*T-2n*E3-21n*me>0n && 3n*v-E3-21n*(rp-T)-21n*me>0n &&
  v+645000n*D-5n*rp>3n*me && v-4n*rp>4n*me && 4n*rp+4n*me<v))
  throw Error("high-regime affine comparison");
}
console.log(r);

})();

;(()=>{
// height and rootfree
// Stable root-free sheared determinant sector and two affine p bounds.
"use strict";
const D=6000000000000n,h0=157562000n;
for(const [H,useHeight] of [[h0,false],[159130000n,false],[159130000n,true],[162580000n,true]]){
 const h=H*6000n,p0=useHeight?(13n*h/4n-313812500n*6000n):D-5n*h-9762000000n,p1=4n*h/3n+3258000000n;
 const z=h-300000000n,v=D-h,R=117500000n*6000n,rp=163302000n*6000n-45n*(h-157890000n*6000n)/100n;
 const E=8n*rp-v,w1=v-7n*(rp-R),w2=8n*R-E,J=6n*(z-R);
 if(!(w1>E&&w2>E&&J>2n*(p1-R)&&J>D-2n*p0-3n*R&&J>D-2n*p0-w1&&J>D-2n*p0-w2))throw Error("root-free margin");
}
// Primitive height bound at p=(13/4)h - .3138125.
// Multiply the exponent L_A by 16 D^2 (1-h); evaluate its parabola.
const Q=1000000000n,eta=100n,low=157562000n,high=162580000n;
function poly(h){
 const p4=13n*h-1255250000n;
 return (48n*Q+36n*p4-832n*h+1264n*eta)*(Q-h)+24n*p4*(4n*Q-2n*p4);
}
const cc=poly(0n),aa=(poly(1n)+poly(-1n))/2n-cc,bb=(poly(1n)-poly(-1n))/2n;
if(!(aa<0n&&4n*aa*cc>bb*bb))throw Error("height maximum");
for(const h of [low,high]){
 const p4=13n*h-1255250000n,v=Q-h;
 const num=p4*(4n*Q-2n*p4)+16n*eta*v;
 if(!(5n*num<16n*v*v && 6n*num>16n*v*v))throw Error("height Taylor weights");
}
// 6t>v on the height line follows by concavity of 6*num-16v^2;
// 5t<v follows from p(1-2p)<=1/8 and v>=.8375.
console.log("root-free and global primitive-height comparisons passed");

})();

;(()=>{
// third-degree rectangular fit
// Rational rectangle check for the three-degree rectangular fallback.
"use strict";
const Q=1000000000n,H0=157562000n,H1=162580000n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const t=p=>p*(Q-2n*p);
let n=0,mins={};
for(let h=H0;h<H1;h+=5000n){
 const H=min(h+5000n,H1),rlo=(100n*163300000n-45n*(H-157890000n))/100n,rhi=ceil(100n*163100000n-45n*(h-157890000n),100n);
 const P0=Q-ceil(5010n*H,1000n)-1000n,P1=ceil(4010n*H,3000n)+1000n;
 for(let p=P0;p<P1;p+=10000n){
  const P=min(p+10000n,P1),g0=h-ceil(t(P),Q-H)-100n,g1=H-t(p)/(Q-h)-100n;
  const a0=p-rhi,a1=P-rlo;
  const j0=min(35780000n+175n*(h-157890000n)/100n,a0-20000n),j1=min(35780000n+ceil(175n*(H-157890000n),100n),a1-20000n);
  const k0=8n*g0-30000n,k1=8n*g1-30000n;
  const m={a:a0,j:j0,degree3:d3(g0,a1,j1),vol:3n*j0+k0-Q-4n*P+10n*rlo,b0:j0-Q+2n*p+4n*rlo,
   quadTarget:k0>=3n*a1&&k0>Q-2n*p-4n*rlo?Q:4n*a0-k1,quadRound:k0-a1,quadTail:k0-4n*P+5n*rlo,quadStrip:k0-4n*P-H+Q,cubicStrip:Q-H-4n*rhi};
  for(const [key,v] of Object.entries(m)){if(v<=0n)throw Error([key,h,H,p,P,v].map(String));mins[key]=key in mins?min(mins[key],v):v;}
  n++;
 }
}
function d3(g,a,j){return (g*(2n*a+j)-a*j)/Q;}
console.log({n,minScaled:Object.fromEntries(Object.entries(mins).map(([k,v])=>[k,String(v)]))});

})();

;(()=>{
// degree-four, five, six budgets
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
for(const [m,R,S] of [[4n,158700000n,58n],[5n,155680000n,72n],[6n,152850000n,85n]]){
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
     const jl=min(4n*glo-160000n,alo-10000n),jh=min(4n*ghi-160000n,ahi-10000n);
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
