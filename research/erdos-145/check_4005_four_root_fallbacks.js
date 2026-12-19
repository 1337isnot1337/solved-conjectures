// Erdős dot 2, #145. Four-root small and sparse-pole fallbacks.
// Comparison 4.005, h<=.157732, radius r5=.15385 or the stronger r6.
// For u<=.08, the sum B of the remaining THREE exponents is <=.24,
// not merely .16 as for exactly three roots. The one-flag formula only
// needs s,u,total B; synthetic [s,u,B-u,0] supplies precisely those.
// For u>=.08 and w+a<=.04 the two-flag formula may bound w by w+a;
// synthetic [s,u,w+a,0] conservatively sets the first excluded radius,
// with the correct totals and retained exponents. All stages have z
// >=.157561, p<=.210837, b<=.580477 and v>=.842268.
// This does not assume that the earlier three-root fallback extends to
// four roots, and does not use any primitive-denominator restriction.
function simplex(F,L,A){
 if(L.length===1){const b=L[0],a=A[0][0],x=-b/a;return Math.min(F,F+b+a/2,a>0&&x>0&&x<1?F+b*x/2:Infinity);}
 if(L.length===2){const [l,m]=L,[a,b]=A[0],c=A[1][1];let r=Infinity;
 const f=(x,y)=>{if(x>=0&&y>=0&&x+y<=1)r=Math.min(r,F+l*x+m*y+a*x*x/2+b*x*y+c*y*y/2);};
 f(0,0);f(0,1);f(1,0);f(-l/a,0);f(0,-m/c);
 let D=a+c-2*b,t=(-l+m+c-b)/D;f(t,1-t);
 D=a*c-b*b;f((-c*l+b*m)/D,(-a*m+b*l)/D);
 return r;}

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



// Fixed worst-case strip constants. Exponents are expressed in units of 1/10^9.
// Integer box endpoints in (s,g,E,d) with roots (s,s-g,(E-2s+g+d)/2,(E-2s+g-d)/2).
const Q=1000000000,Z=157561000,P=210837000,V=842268000,B0=580477000;
const RAD=[153870000,151420000,153420000],R6=151400000,J6=79932000,LIM=94100000;
const min=Math.min,max=Math.max;
const coords=([s,g,E,d])=>[s,s-g,(E-2*s+g+d)/2,(E-2*s+g-d)/2];
function data(T,kind){
 const [s,u,w,a]=T,E=s+u+w+a,B=w+a,r=RAD[kind],q6=V+E-6*r,q7=V+E-7*r,q8=V+E-8*r,ee=min(q7,B),c=min(q8,a,ee);
 const den2=u-w>100000&&q8>100000&&q6>B+100000&&min(2*a+c,a+ee,2*ee)>B+100000;
 const den3=w-a>100000&&q7>a+100000&&q8>100000;
 return [r,den2,den3,den2?J6+2*P+2*R6-Q+B:LIM,den3?J6+2*P+3*R6-Q+a:LIM];
}
// flag = [k,K,active,blend,groups,mode,A]; mode 0 ordinary power, 1
// integer quadratic mixed, 2/3/4 rational mixed (global/degree-two/degree-three
// denominator), 5 old horizontal principal parts, 6/7/8 rational degree six.
function model(T,kind,more=false){
 const [s,u,w,a]=T,E=s+u+w+a,[r,d2,d3,L2,L3]=data(T,kind);
 const W=(t,K)=>min(V+E-K*(r-t),(K+1)*t),order=t=>[6,7,8,9].reduce((K,L)=>W(t,L)>W(t,K)?L:K);
 const t=s+2000,KO=order(t),w0=W(t,KO);
 const result=[[min(Z-t,r-t,w0-2*E,6*(Z-t)-max(2*(P-t),B0-3*t,B0+E-w0,0)),[0,KO]]];
 for(let k=1;k<=4;k++){
  const b=T.slice(k).reduce((a,b)=>a+b,0),base=(T[k]??0)+2000;
  let ok=[];
  for(let K=max(6,2*k);K<=9;K++){
   if(K===2*k&&V+E-K*r-2*b<=0)continue;
   const C=[base,(K===2*k?0:(K*r-V-E+2*b)/(K-2*k)+2000),2*b/(K+1-2*k)+2000];
   const R=max(...C);
   if(R<T[k-1])ok.push([R,K,C.indexOf(R)]);
  }
  ok.sort((a,b)=>a[0]-b[0]);if(!more)ok=ok.slice(0,1);
  for(const [R0,K,active] of ok)
   for(const blend of (more?[0,20,40,60,80,90,94,97,99]:[0,40,80,94])) {
    const R=R0+(T[k-1]-R0)*blend/100;
    for(let mask=0;mask<1<<(k-1);mask++){
     if(T.slice(0,k-1).some((t,i)=>(mask>>i&1)&&t-T[i+1]<=2000)) continue;
     let l=0,G=[];
     const d=i=>i*T[i]+T.slice(i).reduce((a,b)=>a+b,0);
     for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){
      const ka=order(T[l]),kb=order(T[i]),beta=min(W(T[l],ka)-2*d(l),W(T[i],kb)-2*d(i))-800;
      G.push([l,i,ka,kb,beta,d(i)]);l=i+1;
     }
     const margin=min(T[k-1]-R,...G.map(g=>g[4]));if(margin<=0)continue;
     const rr=G.map(g=>T[g[0]]),N=G.map(g=>g[1]-g[0]+1),bet=G.map(g=>g[4]);
     let modes=[0,1,5];
     for(let mode of modes){
      const J=(t,d)=>{
       if(mode===17||mode===18){const j=mode-14;return max((j-1)*(P-t),B0-j*t,j*P-(j+1)*t,j*P-d,0);}
       if(mode>=13){const j=mode-10;return max(j*(P-t),B0-(j+1)*t,B0-d,0);}
       if(mode===0||mode===1||mode===5)return max(2*(P-t),B0-3*t,B0-d,0);
       const ell=[LIM,L2,L3][(mode-2)%4];
       return max(P-t,J6+2*(R6-t),J6+3*(R6-t),ell+B0-4*t,ell+B0-d,mode>=6?2*(P-t):0,0);
      };
      let J0=J(R,k*R+b),Jv=G.map(g=>J(T[g[1]],g[5])),F,L,M;
      const jump=mode===3||mode===7?min(T[1]-T[2]-100000,V+E-8*r-100000,V+E-6*r-(T[2]+T[3])-100000,
        (()=>{const B=T[2]+T[3],ee=min(V+E-7*r,B),c=min(V+E-8*r,T[3],ee);return min(2*T[3]+c,T[3]+ee,2*ee)-B-100000;})()):
        mode===4||mode===8?min(T[2]-T[3]-100000,V+E-7*r-T[3]-100000,V+E-8*r-100000):Q;
      const bands=min(...G.slice(1).map(g=>T[g[0]-1]-T[g[0]]-2000),Q);
      const push=(F,L,M,A=0,m=margin)=>{const sc=min(m,jump,bands,simplex(F,L,M));if(sc>0)result.push([sc,[k,K,active,blend,G.map(g=>g.slice(0,4)),mode,A]]);};
      if(mode===5){
       Jv=G.map((g,i)=>(g[5]-b)/k+bet[i]/(2*k));
       if(min(...Jv)<=R)continue;
       F=2*Z-P-R;L=rr.map(t=>2*(R-t));
       M=rr.map((t,i)=>rr.map((u,j)=>min(t,u)+min(Jv[i],Jv[j])-2*R+(i===j?bet[i]/(2*N[i]):0)));
       push(F,L,M,0,min(margin,min(...Jv)-R));
      }else if(mode===0||mode>=6){
       const n=mode>=17?2*(mode-14)+1:mode>=13?2*(mode-10)+1:6;
       F=n*(Z-R)-J0;L=rr.map(t=>2*n*(R-t));
       M=rr.map((t,i)=>rr.map((u,j)=>2*n*(min(t,u)-R)+2*(J0-max(Jv[i],Jv[j]))+(i===j?n*bet[i]/N[i]:0)));
       push(F,L,M);
      }else{
       for(let A of (more?[28,32,36,40,44,48,52,56]:[36,40,44])){
        const C=1-A/100;
        F=Z-R-(P-R)*(1-C)**2-J0*C*C/4;L=rr.map(t=>2*(R-t)*C);
        M=rr.map((t,i)=>rr.map((u,j)=>C*C*(2*(min(t,u)-R)+(J0-max(Jv[i],Jv[j]))/2+(i===j?bet[i]/N[i]:0))));
        push(F,L,M,A);
       }
      }
     }
    }
   }
 }
 return result.sort((a,b)=>b[0]-a[0]);
}

const SCL=504000n,U=1000000000n*SCL,cvt=x=>BigInt(2*x)*SCL/2n;
const mn=(...a)=>a.reduce((x,y)=>x<y?x:y),mx=(...a)=>a.reduce((x,y)=>x>y?x:y);
function verify(T,kind,flag){
 const [s,u,w,a]=T.map(cvt),S=[s,u,w,a],E=s+u+w+a,r=cvt(RAD[kind]),v=cvt(V),p=cvt(P),z=cvt(Z),b0=cvt(B0),r6=cvt(R6),j6=cvt(J6);
 const W=(t,K)=>mn(v+E-K*(r-t),(K+1n)*t);
 const [k,K,active,blend,G,mode,aa]=flag,K0=BigInt(K);
 if(!k){const t=s+cvt(2000),w0=W(t,K0);return mn(z-t,r-t,w0-2n*E,6n*(z-t)-mx(2n*(p-t),b0-3n*t,b0+E-w0,0n))>0n;}
 const k0=BigInt(k),B=S.slice(k).reduce((a,b)=>a+b,0n),e=cvt(2000);
 const Bstar=w+a,q6=v+E-6n*r,q7=v+E-7n*r,q8=v+E-8n*r,ee=mn(q7,Bstar),cc=mn(q8,a,ee);
 const gap=cvt(100000),L2=j6+2n*p+2n*r6-U+Bstar,L3=j6+2n*p+3n*r6-U+a;
 if(mode===3||mode===7){
  if(!(u-w>gap&&q8>gap&&q6>Bstar+gap&&mn(2n*a+cc,a+ee,2n*ee)>Bstar+gap))return false;
 }
 if(mode===4||mode===8){
  if(!(w-a>gap&&q7>a+gap&&q8>gap))return false;
 }
 const ell=[cvt(LIM),L2,L3][(mode-2)%4];
 const J=(t,d)=>{
   if(mode===17||mode===18){const j=BigInt(mode-14);return mx((j-1n)*(p-t),b0-j*t,j*p-(j+1n)*t,j*p-d,0n);}
   if(mode>=13){const j=BigInt(mode-10);return mx(j*(p-t),b0-(j+1n)*t,b0-d,0n);}
   if(mode===0||mode===1||mode===5)return mx(2n*(p-t),b0-3n*t,b0-d,0n);
   return mx(p-t,j6+2n*(r6-t),j6+3n*(r6-t),ell+b0-4n*t,ell+b0-d,mode>=6?2n*(p-t):0n,0n);
 };
 if(K===2*k&&v+E-K0*r<=2n*B)return false;
 const C=[(S[k]??0n)+e,(K===2*k?0n:(K0*r-v-E+2n*B)/(K0-2n*k0)+e),2n*B/(K0+1n-2n*k0)+e];
 const bl=BigInt(blend),R=(mx(...C)*(100n-bl)+bl*S[k-1])/100n,Ra=(C[active]*(100n-bl)+bl*S[k-1])/100n;
 if(!(R<S[k-1]&&R<r))return false;
 const J0=J(Ra,k0*Ra+B),bet=[],jv=[],rr=[],N=[];
 for(const [l,i,ka,kb] of G){
  if(l&&S[l-1]<=S[l]+e)return false;
  const D=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n);
  const d=D(i),beta=mn(W(S[l],BigInt(ka))-2n*D(l),W(S[i],BigInt(kb))-2n*d)-cvt(800);
  if(beta<=0n)return false;
  bet.push(beta);rr.push(S[l]);N.push(BigInt(i-l+1));
  jv.push(mode===5?24n*(d-B)/k0+12n*beta/k0:J(S[i],d));
 }
 if(mode===5){
  if(mn(...jv)<=24n*R)return false;
  return onSimplex(24n*(2n*z-p-R),rr.map(t=>48n*(R-t)),rr.map((t,i)=>rr.map((u,j)=>24n*(mn(t,u)-2n*R)+mn(jv[i],jv[j])+(i===j?12n*bet[i]/N[i]:0n))));
 }
 if(mode===0||mode>=6){
   const n=mode>=17?BigInt(2*(mode-14)+1):mode>=13?BigInt(2*(mode-10)+1):6n;
   // common scale 12 to make all cluster-size denominators exact
   return onSimplex(12n*(n*(z-R)-J0),rr.map(t=>24n*n*(R-t)),rr.map((t,i)=>rr.map((u,j)=>24n*n*(mn(t,u)-R)+24n*(J0-mx(jv[i],jv[j]))+(i===j?12n*n*bet[i]/N[i]:0n))));}
 const A=BigInt(aa),H=100n-A;
 return onSimplex(40000n*(z-R)-4n*(p-R)*A*A-J0*H*H,rr.map(t=>800n*(R-t)*H),rr.map((t,i)=>rr.map((u,j)=>H*H*(8n*(mn(t,u)-R)+2n*(J0-mx(jv[i],jv[j]))+(i===j?4n*bet[i]/N[i]:0n)))));
}
// SCL divisible by all denominators after half-integer transforms, including
// the divisions by K-2k, K+1-2k and blend denominator 10. N<=4 divides 12.
function constraints(kind){
 const cap=[542392000,520342000,538342000][kind];  // 9r'-(1-h0)
 return [
  [[1,-1,0,0],Q], // redundancy
  [[-1,1,0,0],-80000000], // u>=.08
  [[-4,3,1,1],0], // w<=u
  [[2,-1,-1,1],0], // a>=0
  [[2,-1,-1,0],-40000000], // w+a>=.04
  [[0,0,1,0],cap]
 ];
}
function tighten(lo,hi,coeff){
 for(let j=0;j<6;j++){
  let change=false;
  for(const [a,C] of coeff){
   const x=a.reduce((s,t,i)=>s+t*(t>0?lo[i]:hi[i]),0);
   if(x>C)return false;
   for(let i=0;i<4;i++)if(a[i]){
    const d=Math.ceil((C-x)/Math.abs(a[i]));
    if(a[i]>0&&lo[i]+d<hi[i]){hi[i]=lo[i]+d;change=true;}
    if(a[i]<0&&hi[i]-d>lo[i]){lo[i]=hi[i]-d;change=true;}
   }
  }
  if(!change)break;
 }
 return true;
}

function runFallback(which,limit){
 const R=RAD[0]-20000,axes=[2,2,1],S=[[[115900000,which===0?0:80000000,0],[R,which===0?80000000:R,which===0?240000000:40000000],0]];
 let n=0,leaves=0,dead=0,depth=0,miss=null,types={};
 const coord=([s,u,B])=>which===0?[s,u,B-u,0]:[s,u,B,0];
 while(S.length){
  const [l,h,d]=S.pop();n++;depth=max(depth,d);
  if(l[1]>h[0]||(which===0&&(l[2]>3*h[1]||h[2]<l[1]))){dead++;continue;}
  h[1]=min(h[1],h[0]);if(which===0){l[1]=max(l[1],Math.floor(l[2]/3));h[1]=min(h[1],h[2]);l[2]=max(l[2],l[1]);h[2]=min(h[2],3*h[1]);}
  if(l.some((x,i)=>x>h[i])){dead++;continue;}
  const T=coord(l.map((x,i)=>(x+h[i])/2)),vv=Array.from({length:8},(_,k)=>coord(l.map((x,i)=>k>>i&1?h[i]:x)));
  const k0=which===0?1:2;
  let flags=model(T,0).filter(([sc,f])=>sc>0&&(f[0]===0||f[0]===k0||(which===1&&f[0]===1)));
  // The synthetic w=B-u in one-pole mode is only allowed because no retained flag uses it.
  let ok=false;
  const test=ls=>{
   for(const [sc,f] of ls)if(vv.every(t=>verify(t,0,f))){
    const key=f[0]+":"+f[5];types[key]=(types[key]??0)+1;leaves++;ok=true;break;
   }
  };
  test(flags);if(ok)continue;
  const j=l.reduce((r,x,i)=>(h[i]-x)*axes[i]>(h[r]-l[r])*axes[r]?i:r,0),m=Math.floor((l[j]+h[j])/2);
  if((h[j]-l[j])*axes[j]<300000){
   flags=model(T,0,true).filter(([sc,f])=>sc>0&&(f[0]===0||f[0]===k0||(which===1&&f[0]===1)));test(flags);if(ok)continue;
  }
  if(n>limit||(h[j]-l[j])*axes[j]<10000||m<=l[j]||m>=h[j]){miss={l,h,T,flags:flags.slice(0,3)};break;}
  const L=l.slice(),H=h.slice();L[j]=m;H[j]=m;
  S.push([L,h,d+1],[l,H,d+1]);
 }
 return {which,n,leaves,dead,depth,miss,types,pending:S.length};
}

for(let k=0;k<=1;k++){
 const x=runFallback(k,8000);
 if(x.miss||x.pending||x.leaves!==[1,9][k])throw Error(JSON.stringify(x));
 console.log(x);
}
// s<=.1159: root-free disk R=.116, E<=4s. Use order nine and bound
// W>=min(V+E-9(r'-R),10R). The two W-2E inequalities and the
// ordinate cost are checked on their respective worst endpoints.
;(()=>{
 const q=1000000000n,z=157561000n,r=153870000n,R=116000000n,
   v=842268000n,E=463600000n,p=210837000n,b=580477000n;
 const W0=v-9n*(r-R), W1=10n*R;
 const cost=[2n*(p-R),b-3n*R,b-W0,b+E-W1,0n];
 if(!(W0>E&&W1>2n*E&&r>R&&cost.every(j=>6n*(z-R)>j)))throw Error("root-free");
})();

// Five-root audit. E<=.392122 from the seventh/eighth jets. Where
// u<=.08 there can be FOUR slow roots, not three: use B<=4u and
// s+B<=.392122. The same synthetic coordinate [s,u,B-u,0] preserves
// exactly what the one-retained-pole contour uses. In the u>=.08 and
// B3<=.04 case the two-pole certificate above depends only on the
// aggregate tail bound and works for any number of excluded roots.
// Root-free s<=.1159 is valid for five since E<=.392122<.4636; for the
// six-root sector E<.215, a stronger comparison. If E<.215 and
// s>.1159, then B<.0991, or B_tail<.0191 when u>=.08, both covered.
function runFiveFallback(which,limit){
 const R=RAD[0]-20000,axes=[2,2,1],S=[[[115900000,which===0?0:80000000,0],[R,which===0?80000000:R,which===0?276222000:40000000],0]];
 let n=0,leaves=0,dead=0,depth=0,miss=null,types={};
 const coord=([s,u,B])=>which===0?[s,u,B-u,0]:[s,u,B,0];
 while(S.length){
  const [l,h,d]=S.pop();n++;depth=max(depth,d);
  if(l[1]>h[0]||(which===0&&(l[2]>4*h[1]||h[2]<l[1]))){dead++;continue;}
  h[1]=min(h[1],h[0]);if(which===0){h[0]=min(h[0],392122000-l[2]);h[2]=min(h[2],392122000-l[0]);}if(which===0){l[1]=max(l[1],Math.floor(l[2]/4));h[1]=min(h[1],h[2]);l[2]=max(l[2],l[1]);h[2]=min(h[2],4*h[1]);}
  if(l.some((x,i)=>x>h[i])){dead++;continue;}
  const T=coord(l.map((x,i)=>(x+h[i])/2)),vv=Array.from({length:8},(_,k)=>coord(l.map((x,i)=>k>>i&1?h[i]:x)));
  const k0=which===0?1:2;
  let flags=model(T,0).filter(([sc,f])=>sc>0&&(f[0]===0||f[0]===k0||(which===1&&f[0]===1)));
  // The synthetic w=B-u in one-pole mode is only allowed because no retained flag uses it.
  let ok=false;
  const test=ls=>{
   for(const [sc,f] of ls)if(vv.every(t=>verify(t,0,f))){
    const key=f[0]+":"+f[5];types[key]=(types[key]??0)+1;leaves++;ok=true;break;
   }
  };
  test(flags);if(ok)continue;
  const j=l.reduce((r,x,i)=>(h[i]-x)*axes[i]>(h[r]-l[r])*axes[r]?i:r,0),m=Math.floor((l[j]+h[j])/2);
  if((h[j]-l[j])*axes[j]<300000){
   flags=model(T,0,true).filter(([sc,f])=>sc>0&&(f[0]===0||f[0]===k0||(which===1&&f[0]===1)));test(flags);if(ok)continue;
  }
  if(n>limit||(h[j]-l[j])*axes[j]<10000||m<=l[j]||m>=h[j]){miss={l,h,T,flags:flags.slice(0,3)};break;}
  const L=l.slice(),H=h.slice();L[j]=m;H[j]=m;
  S.push([L,h,d+1],[l,H,d+1]);
 }
 return {which,n,leaves,dead,depth,miss,types,pending:S.length};
}

const five=runFiveFallback(0,12000);
if(five.miss||five.pending||five.leaves!==2)throw Error(JSON.stringify(five));
console.log(five);
