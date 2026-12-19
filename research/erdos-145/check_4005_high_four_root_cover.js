// Erdős dot 2, #145. Exact high-energy four-root contour union at 4.005.
// Windows and E caps: check_4005_retuned_four_root_windows.js.
// Slowest-root cutoff a>.0925 above E=.498742:
// check_4005_slow_root_degree_seven.js. Sparse-pole fallbacks are separate.
// Uses weighted graded supports from check_4005_three_family_shear.js
// and check_4005_pure_graded_shear.js, plus the earlier ordinary/rational
// modes. Together with the sparse-pole fallbacks, this checks both
// complete energy envelopes of the genuinely linear, quartic-B four-root
// case. It does not by itself assert the full 4.005 moment transfer.
//
// Additional modes 13,14 use cubic or quartic integer Taylor rounding,
// allowing one or two adjacent integer leading coefficients to avoid
// zero leading terms. Modes 17,18 give a cheaper rounded highest jet:
// let d=3 or 4, alpha_d the reciprocal Taylor coefficient in integer x,
// rho=(d+2)*p-1>0. Choose b from two adjacent positive integers near
// 1/|alpha_d|, with highest numerator coefficient sign(alpha_d).
// Then b~X^rho and |b*alpha_d-c_d|<<X^(-rho); round all lower terms.
// A cubic has pure seventh coefficient c3*(b*B4+D1*c3), so at most
// one of the two b choices cancels it. A quartic has nonzero D1*c4^2
// in degree nine. The ordinate exponent is the max of (d-1)(p-t),
// b_exp-d*t, d*p-(d+1)*t, d*p-root_sum, and zero. These terms bound
// lower rounding, the sharpened highest rounding, the tail, and the
// small-root correction. Degree n=2d+1 gives the stated power basis.
//
// Domain (E,g0,g1,g2) uses consecutive exponent gaps s-u,u-w,w-a.
// Clip each box by the actual affine constraints. All matrix entries,
// bounds, cofactors and evaluated vertex numerators are small safe
// integers; there is no floating rounding in the vertex enumeration.
// The adjugate gives each intersection numerator and denominator;
// the inequality tests use cross-multiplication. Every bounded
// nonempty polytope has a vertex at four independent active constraints.
// Exact BigInt simplex tests at those vertices then prove all points.
// Floats only select candidate flags. The accepted totals are asserted.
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
const RAD=[153700000,151320000,153420000],R6=151300000,J6=79180000,LIM=104400000;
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
     let modes=[0,1,5,13,14,17,18];if(kind===0){modes.push(2,6);if(d2)modes.push(3,7);if(d3)modes.push(4,8);}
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

const SCL=145152000n,U=1000000000n*SCL,cvt=x=>BigInt(2*x)*SCL/2n;
const mn=(...a)=>a.reduce((x,y)=>x<y?x:y),mx=(...a)=>a.reduce((x,y)=>x>y?x:y);
function verify(T,kind,flag){
 const [s,u,w,a]=(typeof T[0]==='bigint'?T:T.map(cvt)),S=[s,u,w,a],E=s+u+w+a,r=cvt(RAD[kind]),v=cvt(V),p=cvt(P),z=cvt(Z),b0=cvt(B0),r6=cvt(R6),j6=cvt(J6);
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
 const cap=[540862000,519442000,538342000][kind];  // 9r'-(1-h0)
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
function gradedHeuristic(T,kind){
 const [s,u,w,a]=T,E=s+u+w+a,r=RAD[kind],out=[];
 const W=(t,K)=>min(V+E-K*(r-t),(K+1)*t),ord=t=>[6,7,8,9].reduce((K,L)=>W(t,L)>W(t,K)?L:K);
 const JT=(t,d)=>[[3*P-4*t,3*P-d,5*P-Q],[3*P-3*t,3*P-d,5*P-Q],[B0-4*t,B0-d,0]],J=(t,d)=>JT(t,d).map(a=>max(...a));
 const d=i=>i*T[i]+T.slice(i).reduce((s,x)=>s+x,0);
 for(let k of [4,3,2,1]){
  const B=T.slice(k).reduce((x,y)=>x+y,0);
  for(let K=max(6,2*k);K<=9;K++){
   if(K===2*k&&V+E-K*r<=2*B)continue;
   const C=[(T[k]??0)+2000,K===2*k?0:(K*r-V-E+2*B)/(K-2*k)+2000,2*B/(K+1-2*k)+2000],R0=max(...C);
   if(R0>=T[k-1])continue;
   const act=C.indexOf(R0);
   for(let blend of [95,90,98,80,60,20,0]){
    const R=R0+(T[k-1]-R0)*blend/100,J0=J(R,k*R+B),af=JT(R,k*R+B).map(a=>a.indexOf(max(...a)));
    for(let mask=0;mask<1<<(k-1);mask++){
     if(T.slice(0,k-1).some((t,i)=>(mask>>i&1)&&t-T[i+1]<=2000))continue;
     let l=0,G=[];
     for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){
      const ka=ord(T[l]),kb=ord(T[i]),be=min(W(T[l],ka)-2*d(l),W(T[i],kb)-2*d(i))-800;
      G.push([l,i,ka,kb,be,min(...J(T[i],d(i)).map((j,a)=>J0[a]-j))]);l=i+1;
     }
     if(G.some(g=>g[4]<=0||g[5]<0))continue;
     const F=Z-R-(3*J0[0]+3*J0[1]+J0[2])/49,L=G.map(g=>2*(R-T[g[0]]));
     const M=G.map((g,i)=>G.map((h,j)=>2*(min(T[g[0]],T[h[0]])-R)+2*min(g[5],h[5])/7+(i===j?g[4]/(g[1]-g[0]+1):0)));
     const sc=min(T[k-1]-R,...G.map(g=>g[4]),simplex(F,L,M));
     if(sc>0)out.push([sc,[k,K,act,blend,G.map(g=>g.slice(0,4)),20,af]]);
    }
   }
  }
 }
 return out.sort((x,y)=>y[0]-x[0]);
}
function gradedVerify(T,kind,flag){
 const S=(typeof T[0]==='bigint'?T:T.map(cvt)),[s,u,w,a]=S,E=s+u+w+a,r=cvt(RAD[kind]),v=cvt(V),p=cvt(P),z=cvt(Z),b0=cvt(B0),e=cvt(2000);
 if(kind===1&&!(a>cvt(100000)&&v+E-8n*r>cvt(100000)))return false;
 const [k,K,active,blend,G,mode,af]=flag,k0=BigInt(k),K0=BigInt(K),B=S.slice(k).reduce((a,b)=>a+b,0n);
 const W=(t,K)=>mn(v+E-K*(r-t),(K+1n)*t);
 if(K===2*k&&v+E-K0*r<=2n*B)return false;
 const C=[(S[k]??0n)+e,(K===2*k?0n:(K0*r-v-E+2n*B)/(K0-2n*k0)+e),2n*B/(K0+1n-2n*k0)+e],bl=BigInt(blend);
 const R=(mx(...C)*(100n-bl)+bl*S[k-1])/100n,Ra=(C[active]*(100n-bl)+bl*S[k-1])/100n;
 if(!(R<S[k-1]&&R<r))return false;
 const JT=(t,d)=>[[3n*p-4n*t,3n*p-d,5n*p-U],[3n*p-3n*t,3n*p-d,5n*p-U],[b0-4n*t,b0-d,0n]];
 const JA=JT(Ra,k0*Ra+B),J0=JA.map(a=>mx(...a)),bet=[],rr=[],N=[],de=[];
 for(const [l,i,ka,kb] of G){
  if(l&&S[l-1]<=S[l]+e)return false;
  const D=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n),d=D(i);
  const beta=mn(W(S[l],BigInt(ka))-2n*D(l),W(S[i],BigInt(kb))-2n*d)-cvt(800);
  const delta=mn(...JT(S[i],d).map((t,j)=>JA[j][af[j]]-mx(...t)));
  if(beta<=0n||delta<0n)return false;
  bet.push(beta);rr.push(S[l]);N.push(BigInt(i-l+1));de.push(delta);
 }
 const F=588n*(z-R)-12n*(3n*J0[0]+3n*J0[1]+J0[2]),L=rr.map(t=>1176n*(R-t));
 const M=rr.map((t,i)=>rr.map((u,j)=>1176n*(mn(t,u)-R)+168n*mn(de[i],de[j])+(i===j?588n*bet[i]/N[i]:0n)));
 return onSimplex(F,L,M);
}

function runClip(kind,lim,E0=235900000,E1=(kind===0?540862000:519442000),extra=[]){
 const R=RAD[kind]-20000,CF=[
 [[1,3,2,1],4*R],
 [[-1,1,-2,-1],-320000000],
 [[-1,1,2,1],-80000000],
 [[-1,1,2,3],0],
 [[-1,-3,-2,-1],-463600000],
 ];
 if(E0>=498742000)CF.push([[-1,1,2,3],-370000000]);
 CF.push(...extra);
 const clip=clipping(CF),W=[1,3,2,2],count={};let stack=[];
 // Directly align boxes with the pole-repartition thresholds.
 const spans=[[0,6000],[6000,112000],[112000,R]];
 for(const [a,b] of spans)for(const [c,d] of spans)for(const [e,f] of spans)
  stack.push([[E0,a,c,e],[E1,b,d,f],0,[]]);
 let n=0,leaves=0,dead=0,depth=0,miss=null,cv=0;
 while(stack.length){
  if(n>=lim)break;
  const [l,h,z,carry]=stack.pop();n++;depth=max(depth,z);
  if(CF.some(([a,b])=>a.reduce((s,x,i)=>s+x*(x>0?l[i]:h[i]),0)>b)){dead++;continue;}
  const V=clip.vertices(l,h);
  if(!V.length){dead++;continue;}
  cv+=V.length;
  const vv=V.map(A=>rationalRoots(A,SCL));
  const T=vv.reduce((a,t)=>a.map((x,i)=>x+Number(t[i])/Number(SCL)),[0,0,0,0]).map(x=>x/vv.length);
  let ok=false;
  const test=flags=>{
   for(const f of flags)if(vv.every(t=>f[5]===21?pureVerify(t,kind,f):f[5]===20?gradedVerify(t,kind,f):verify(t,kind,f))){
    const k=f[5]??-1;count[k]=(count[k]??0)+1;leaves++;ok=true;return;
   }
  };
  test(carry);if(ok)continue;
  let proto=model(T,kind),gg=[];
  const E=T.reduce((a,b)=>a+b,0);
  if(kind===0||(T[3]>100000&&842268000+E-8*RAD[kind]>100000)){
   gg=[...gradedHeuristic(T,kind).slice(0,10),...pureHeuristic(T,kind).slice(0,10)];
  }
  let P=[...proto,...gg].filter(x=>x[0]>0).sort((a,b)=>b[0]-a[0]);
  test(P.slice(0,15).map(x=>x[1]));if(ok)continue;
  let j=l.reduce((i,x,k)=>(h[k]-x)*W[k]>(h[i]-l[i])*W[i]?k:i,0),m=Math.floor((l[j]+h[j])/2);
  if((h[j]-l[j])*W[j]<160000){
   proto=model(T,kind,true);P=[...proto,...gg].filter(x=>x[0]>0).sort((a,b)=>b[0]-a[0]);test(P.slice(0,30).map(x=>x[1]));if(ok)continue;
  }
  if(m<=l[j]||m>=h[j]||(h[j]-l[j])*W[j]<4000){miss={l,h,T,P:P.slice(0,3)};break;}
  const L=l.slice(),H=h.slice();L[j]=m;H[j]=m;
  const C=P.slice(0,5).map(x=>x[1]);
  stack.push([L,h,z+1,C],[l,H,z+1,C]);
  if(n%2500===0)progress({kind,n,leaves,depth});
 }
 return {kind,n,leaves,dead,depth,cv,count,miss,pending:stack.length,stack};
}

const choose4=n=>{const a=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++)a.push([i,j,k,l]);return a;};
function detNum(A){
 if(!A.length)return 1;
 return A[0].reduce((s,x,j)=>s+(j%2?-1:1)*x*detNum(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0);
}
function clipping(ineq){
 const A=[];
 for(let j=0;j<4;j++){const row=Array.from({length:4},(_,i)=>+(j===i));A.push(row,row.map(x=>-x));}
 A.push(...ineq.map(x=>x[0]));
 const bases=[];let lcm=1;
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 for(const ids of choose4(A.length)){
  const R=ids.map(i=>A[i]);let d=detNum(R);if(!d)continue;
  const M=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>Math.sign(d)*((i+j)%2?-1:1)*detNum(R.filter((_,k)=>k!==j).map(r=>r.filter((_,k)=>k!==i)))));
  d=Math.abs(d);lcm=lcm/gcd(lcm,d)*d;
  bases.push([ids,d,M,A.filter((_,i)=>!ids.includes(i)),A.map((_,i)=>i).filter(i=>!ids.includes(i))]);
 }
 function vertices(lo,hi){
  const vals=[...lo.flatMap((x,i)=>[hi[i],-x]),...ineq.map(t=>t[1])],V=[],seen=new Set;
  for(const [ids,d,M,rema,rid] of bases){
   const v=ids.map(i=>vals[i]);
   const n=M.map(row=>row[0]*v[0]+row[1]*v[1]+row[2]*v[2]+row[3]*v[3]);
   let pass=true;
   for(let i=0;i<rema.length;i++){
    const row=rema[i];
    if(n[0]*row[0]+n[1]*row[1]+n[2]*row[2]+n[3]*row[3]>d*vals[rid[i]]){pass=false;break;}
   }
   if(!pass)continue;
   const key=n.map(x=>x*(lcm/d)).join(",");
   if(!seen.has(key)){seen.add(key);V.push([n,d]);}
  }
  return V;
 }
 return {vertices,lcm,n:bases.length};
}
function rationalRoots([x,d], scale){
 const [E,g0,g1,g2]=x, den=4*d, a=E-g0-2*g1-3*g2;
 const S=[a+4*(g0+g1+g2),a+4*(g1+g2),a+4*g2,a];
 return S.map(y=>BigInt(y)*(scale/BigInt(den)));
}
function pureHeuristic(T,kind){
 const [s,u,w,a]=T,E=s+u+w+a,r=RAD[kind],out=[];
 const W=(t,K)=>min(V+E-K*(r-t),(K+1)*t),ord=t=>[6,7,8,9].reduce((K,L)=>W(t,L)>W(t,K)?L:K);
 const JT=(t,d)=>[[3*P-4*t,3*P-d,5*P-Q],[3*P-3*t,3*P-d,5*P-Q],[B0-4*t,B0-d,0]],J=(t,d)=>JT(t,d).map(a=>max(...a));
 const d=i=>i*T[i]+T.slice(i).reduce((s,x)=>s+x,0);
 for(let k of [4,3,2,1]){
  const B=T.slice(k).reduce((x,y)=>x+y,0);
  for(let K=max(6,2*k);K<=9;K++){
   if(K===2*k&&V+E-K*r<=2*B)continue;
   const C=[(T[k]??0)+2000,K===2*k?0:(K*r-V-E+2*B)/(K-2*k)+2000,2*B/(K+1-2*k)+2000],R0=max(...C);
   if(R0>=T[k-1])continue;
   const act=C.indexOf(R0);
   for(let blend of [95,90,98,80,60,20,0]){
    const R=R0+(T[k-1]-R0)*blend/100,J0=J(R,k*R+B),af=JT(R,k*R+B).map(a=>a.indexOf(max(...a)));
    for(let mask=0;mask<1<<(k-1);mask++){
     if(T.slice(0,k-1).some((t,i)=>(mask>>i&1)&&t-T[i+1]<=2000))continue;
     let l=0,G=[];
     for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){
      const ka=ord(T[l]),kb=ord(T[i]),be=min(W(T[l],ka)-2*d(l),W(T[i],kb)-2*d(i))-800;
      G.push([l,i,ka,kb,be,min(J0[0]-J(T[i],d(i))[0],J0[2]-J(T[i],d(i))[2])]);l=i+1;
     }
     if(G.some(g=>g[4]<=0||g[5]<0))continue;
     for(const pct of [43,45,48,52,57,63]){
       const A=pct/100,C=1-A,F=Z-R-(P-R)*A*A-C*C*(3*J0[0]+J0[2])/16,L=G.map(g=>2*(R-T[g[0]])*C);
       const M=G.map((g,i)=>G.map((h,j)=>C*C*(2*(min(T[g[0]],T[h[0]])-R)+min(g[5],h[5])/2+(i===j?g[4]/(g[1]-g[0]+1):0))));
       const sc=min(T[k-1]-R,...G.map(g=>g[4]),simplex(F,L,M));
       if(sc>0)out.push([sc,[k,K,act,blend,G.map(g=>g.slice(0,4)),21,af,pct]]);
      }
    }
   }
  }
 }
 return out.sort((x,y)=>y[0]-x[0]);
}
function pureVerify(T,kind,flag){
 const S=(typeof T[0]==='bigint'?T:T.map(cvt)),[s,u,w,a]=S,E=s+u+w+a,r=cvt(RAD[kind]),v=cvt(V),p=cvt(P),z=cvt(Z),b0=cvt(B0),e=cvt(2000);
 if(kind===1&&!(a>cvt(100000)&&v+E-8n*r>cvt(100000)))return false;
 const [k,K,active,blend,G,mode,af,pct]=flag,k0=BigInt(k),K0=BigInt(K),B=S.slice(k).reduce((a,b)=>a+b,0n);
 const W=(t,K)=>mn(v+E-K*(r-t),(K+1n)*t);
 if(K===2*k&&v+E-K0*r<=2n*B)return false;
 const C=[(S[k]??0n)+e,(K===2*k?0n:(K0*r-v-E+2n*B)/(K0-2n*k0)+e),2n*B/(K0+1n-2n*k0)+e],bl=BigInt(blend);
 const R=(mx(...C)*(100n-bl)+bl*S[k-1])/100n,Ra=(C[active]*(100n-bl)+bl*S[k-1])/100n;
 if(!(R<S[k-1]&&R<r))return false;
 const JT=(t,d)=>[[3n*p-4n*t,3n*p-d,5n*p-U],[3n*p-3n*t,3n*p-d,5n*p-U],[b0-4n*t,b0-d,0n]];
 const JA=JT(Ra,k0*Ra+B),J0=JA.map(a=>mx(...a)),bet=[],rr=[],N=[],de=[];
 for(const [l,i,ka,kb] of G){
  if(l&&S[l-1]<=S[l]+e)return false;
  const D=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n),d=D(i);
  const beta=mn(W(S[l],BigInt(ka))-2n*D(l),W(S[i],BigInt(kb))-2n*d)-cvt(800);
  const Tj=JT(S[i],d),delta=mn(JA[0][af[0]]-mx(...Tj[0]),JA[2][af[2]]-mx(...Tj[2]));
  if(beta<=0n||delta<0n)return false;
  bet.push(beta);rr.push(S[l]);N.push(BigInt(i-l+1));de.push(delta);
 }
 const A=BigInt(pct),CC=100n-A;
 const F=480000n*(z-R)-48n*A*A*(p-R)-3n*CC*CC*(3n*J0[0]+J0[2]),L=rr.map(t=>9600n*CC*(R-t));
 const M=rr.map((t,i)=>rr.map((u,j)=>CC*CC*(96n*(mn(t,u)-R)+24n*mn(de[i],de[j])+(i===j?48n*bet[i]/N[i]:0n))));
 return onSimplex(F,L,M);
}

for(const [kind,E0,E1,wanted] of [[0,235900000,498742000,255],[0,519442000,540862000,92],[0,498742000,519442000,27],[1,498742000,519442000,27]]){
 const {stack,...r}=runClip(kind,3500,E0,E1);
 if(r.pending||r.miss||r.leaves!==wanted)throw Error(JSON.stringify(r));
 console.log(r);
}

const alarge=[[[-1,1,2,3],-370000000]], close=[[ [0,0,0,1],100000 ]],
      smallS=[[[1,3,2,1],596000000]];
// For E>=.493, any a<.0925 automatically has w-a>.0001,
// since w-a>=E-2*s-2*a. Below .493 include the close-pair branch.
if(493000000-2*153680000-2*92500000<=100000)throw Error("mid separation");
for(const [lo,hi,ex,count] of [
 [235900000,464000000,[],88],
 [464000000,493000000,alarge,27],
 [464000000,493000000,close,18],
 [464000000,493000000,smallS,27],
 [493000000,498742000,alarge,27],
 [493000000,498742000,smallS,27],
]){
 const {stack,...r}=runClip(1,2400,lo,hi,ex);
 if(r.pending||r.miss||r.leaves!==count)throw Error(JSON.stringify(r));
 console.log(r);
}
