// Erdős dot 2, #145. Combined four-root contour checkpoint.
// The graded mode uses check_4005_three_family_shear.js; other modes
// use the earlier power and mixed supports. Default replays are exact
// continuous boxes, not isolated numerical examples and not a full cover.
// The full union is not yet certified. The next task is to prove the
// certificates cover both radius branches of check_4005_graded_partition.js.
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
const RAD=[153870000,151420000,153420000],R6=151400000,J6=79932000,LIM=104400000;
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
function run(kind,limit,init){
 const axes=[4,2,1,2],rb=RAD[kind]-20000;
 const stack=init??[[[115900000,0,215000000,0],[rb,rb,550000000,rb],0]],CF=constraints(kind),types={};
 let vis=0,dead=0,leaves=0,depth=0,missing=[],nodes=[];
 while(stack.length){
  if(vis>=limit)break;
  vis++;
  if(vis%2000===0)progress({kind,vis,leaves,dead,missing:missing.length,depth});
  const [lo,hi,d]=stack.pop();depth=max(depth,d);
  if(!tighten(lo,hi,CF)){dead++;continue;}
  const T=coords(lo.map((x,i)=>(x+hi[i])/2)),C=gradedHeuristic(T,kind);
  let ok=false;
  const vertices=Array.from({length:16},(_,v)=>coords(lo.map((x,i)=>(v>>i&1)?hi[i]:x)));
  const test=candidates=>{
   for(const [val,flag] of candidates.slice(0,30))if(val>0&&vertices.every(t=>gradedVerify(t,kind,flag))){
    ok=true;leaves++;const key=flag[5]??-1;types[key]=(types[key]??0)+1;
    return;
   }
  };
  test(C);if(ok)continue;
  const i=lo.reduce((j,x,k)=>(hi[k]-x)*axes[k]>(hi[j]-lo[j])*axes[j]?k:j,0),
  mid=Math.floor((lo[i]+hi[i])/2);
  if((hi[i]-lo[i])*axes[i]<200000){test(gradedHeuristic(T,kind));if(ok)continue;}
  if((hi[i]-lo[i])*axes[i]<20000||mid<=lo[i]||mid>=hi[i]){
   missing.push({lo,hi,T,top:C[0]});
   if(missing.length>=8)break;
   continue;
  }
  const a=lo.slice(),b=hi.slice();a[i]=mid;b[i]=mid;
  stack.push([a,hi,d+1],[lo,b,d+1]);
 }
 return {kind,vis,dead,leaves,depth,types,missing,pending:stack.length,stack};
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
 const S=T.map(cvt),[s,u,w,a]=S,E=s+u+w+a,r=cvt(RAD[kind]),v=cvt(V),p=cvt(P),z=cvt(Z),b0=cvt(B0),e=cvt(2000);
 if(!(a>cvt(100000)&&v+E-8n*r>cvt(100000)))return false;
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

const witnesses=[{"T":[153241685,152034785,103408630,101873792],"rad":250000,"flag":[4,9,1,60,[[0,1,8,8],[2,3,8,8]],3,36]},{"T":[152046632,149456668,132701617,88692980],"rad":250000,"flag":[4,9,1,80,[[0,0,8,8],[1,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[145804728,138299102,133181132,81392930],"rad":250000,"flag":[3,7,0,60,[[0,0,8,8],[1,2,8,8]],8,0]},{"T":[143075087,141115648,135074562,73524499],"rad":250000,"flag":[3,7,0,60,[[0,1,8,8],[2,2,8,8]],8,0]},{"T":[152106527,141156814,124056248,83930951],"rad":250000,"flag":[3,7,0,60,[[0,0,8,8],[1,1,8,8],[2,2,8,8]],7,0]},{"T":[147664768,143992836,138976943,110843695],"rad":250000,"flag":[4,9,1,90,[[0,0,8,8],[1,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[147772643,141961034,131745452,92957144],"rad":250000,"flag":[3,7,0,40,[[0,0,8,8],[1,1,8,8],[2,2,8,8]],7,0]},{"T":[144920918,143265388,132270894,73259378],"rad":250000,"flag":[3,7,0,60,[[0,1,8,8],[2,2,8,8]],7,0]},{"T":[153740021,142133618,131605886,71345994],"rad":250000,"flag":[4,9,1,40,[[0,0,8,8],[1,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[150430140,148777150,130669599,91924417],"rad":250000,"flag":[4,8,0,80,[[0,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[149543303,142951892,136272932,109015560],"rad":250000,"flag":[4,8,0,90,[[0,0,8,8],[1,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[151635303,151455890,135717753,92830117],"rad":250000,"flag":[4,8,0,90,[[0,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[151836576,149741360,128562930,96623182],"rad":250000,"flag":[3,7,0,0,[[0,0,8,8],[1,1,8,8],[2,2,8,8]],3,36]},{"T":[153039151,142855148,126753089,105577388],"rad":250000,"flag":[4,8,0,80,[[0,0,8,8],[1,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[150482829,141887300,135269815,70884255],"rad":250000,"flag":[3,7,0,60,[[0,0,8,8],[1,1,8,8],[2,2,8,8]],7,0]},{"T":[152659077,150120509,103155679,93130256],"rad":250000,"flag":[4,9,1,40,[[0,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[150618344,147150578,129681248,77569482],"rad":250000,"flag":[3,7,0,0,[[0,0,8,8],[1,1,8,8],[2,2,8,8]],3,32]},{"T":[153209378,145106562,117054062,78192157],"rad":250000,"flag":[3,7,0,80,[[0,0,8,8],[1,1,8,8],[2,2,8,8]],7,0]},{"T":[145251116,143114520,140890894,82388842],"rad":250000,"flag":[3,7,0,0,[[0,1,8,8],[2,2,8,8]],4,32]},{"T":[153389544,151377566,122039260,84215333],"rad":250000,"flag":[4,9,1,60,[[0,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[153739862,141576422,130166233,113200618],"rad":250000,"flag":[4,9,1,80,[[0,0,8,8],[1,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[151312621,150073973,110761355,103751812],"rad":250000,"flag":[4,9,1,60,[[0,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[150354121,142433107,134568815,82886996],"rad":250000,"flag":[4,9,1,80,[[0,0,8,8],[1,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[150428943,149059097,127124377,76597344],"rad":250000,"flag":[4,8,0,80,[[0,1,8,8],[2,2,8,8],[3,3,8,8]],3,36]},{"T":[153800000,129000000,128500000,128000000],"rad":250000,"flag":[4,9,1,95,[[0,0,8,8],[1,3,8,8]],20,[0,0,0]]},{"T":[153800000,128500000,128500000,128500000],"rad":250000,"flag":[4,8,0,95,[[0,0,8,8],[1,3,8,8]],20,[0,0,0]]}];
for(const {T,rad,flag,fail} of witnesses){
 if(fail||!flag)throw Error("missing witness");
 for(let j=0;j<16;j++){const x=T.map((t,i)=>t+(j>>i&1?rad:-rad));
  if(!(flag[5]===20?gradedVerify(x,0,flag):verify(x,0,flag)))throw Error("weak witness");
 }
}
const strong=[[[147768530,0,520323363,0],[147772863,6575,520342000,9240]],[[147772863,0,520323363,0],[147777197,6575,520342000,9240]],[[147781530,0,520304726,0],[147785864,6575,520323363,9240]],[[147777197,0,520323363,0],[147781530,6575,520342000,9240]],[[147781530,0,520323363,0],[147785864,6575,520342000,9240]],[[147781530,0,520323363,9240],[147785864,6575,520342000,18481]],[[147785864,0,520304726,0],[147790197,6575,520323363,9240]],[[147790197,0,520304726,0],[147794531,6575,520323363,9240]]];
for(const [lo,hi] of strong)for(let j=0;j<16;j++){
 const T=coords(lo.map((x,i)=>j>>i&1?hi[i]:x));
 if(!gradedVerify(T,1,[2,7,0,0,[[0,1,8,8]],20,[1,0,1]]))throw Error("strong witness");
}
console.log({residualBoxes:witnesses.length,strongBoxes:strong.length});
