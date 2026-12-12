// Scratch explorations only, December 2026. The grids use floating point.
// Run node probes.js for the last diagnostic sample. See README.md.
// Obsolete models with an invalid mixed-row bound.
const opttriangle = (p,q,K=90)=>{let w=[],L=[];let d=(b,r)=>{let i=0,a=1;while(b>=a){i++;b-=a;a*=r}return i};for(let u=1;u<=K;u++){let P=p;while(P<=u)P*=p;let m=P-u;for(let t=0;t<=u;t++)for(let n=1;n<=18;n++){let c=d(u-t,p)+(t?2:0);for(let j=0;j<=9;j++){let B=(q**j-1)/(q-1);let lower=n*(u-t/p)/2 +B*m/P;let diff=c+j-1-lower;if(diff>1e-8)w.push([u,t,m,n,j,+diff.toFixed(2)])}}}return w};

// Obsolete models with an invalid mixed-row bound.
const opttr2 = (p,q,K=80)=>{let w=[];let d=(b,r)=>{let i=0,a=1;while(b>=a){i++;b-=a;a*=r}return i};let digit=(v,q)=>v?(v%q)+digit(Math.floor(v/q),q):0;for(let u=1;u<=K;u++){let P=p;while(P<=u)P*=p;let m=P-u;for(let t=0;t<=u;t++)for(let n=1;n<=18;n++){let c=d(u-t,p)+(t?2:0);for(let j=0;j<=10;j++){let B=(q**j-1)/(q-1);if(c+j-1-n*(u-t/p)/2-B*m/P<=1e-10)continue;for(let Q=q;Q<=1e9;Q*=q){let v=Q-n;if(v<B||v<1||P*Q<=25)continue;let M0=B*Q/(P*v);let K=Q/2;if(M0>=K)continue;let val=-1e20,opt;let D=digit(v,q);let T=[M0,K,(D+j)*Q/(P*v),Q-n-2*p/(t||1)];for(let M of T){if(M<M0-1e-9||M>K+1e-9)continue;let H=(u-t)*M+d(u-t,p)+ (t?Math.min(t*Q/p,t*(M+n)/p+2):0);let V=Math.max(D,v*P*M/Q-j);let diff=H-V-u*n-1;if(diff>=-1e-7&&diff>val){val=diff;opt=M}}if(val>=-1e-7)w.push([u,t,m,n,j,Q,+val.toFixed(2),+opt.toFixed(2)])}}}}return w};

// Later diagnostic relaxation. No implication or exhaustiveness claim.
const triallp = (p,q,P,Q)=>{let bad=[]; function d(n,r){let t=0;while(n){t+=n%r;n=Math.floor(n/r)}return t};function k(n,r){let t=1,l=0;while(n>=t){n-=t;t*=r;l++}return l};for(let u=1;u<P;u++)for(let v=1;v<Q;v++){let n=Q-v,m=P-u;if(u*v<=d(u,p)+d(v,q))continue;let best=-1e8,ex=[];for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){let U=u-a,V=v-b
 for(let i=0;i<=200;i++){let l=.5*i/200;
 let dh=Math.max(d(U,p),U*Q*(1-l)-k(U,p))+a*Math.max(Q%p,Q*(1-l)-n-1-b)
 let dv=Math.max(d(V,q),V*P*l-k(V,q))+b*Math.max(P%q,P*l-m-1)
 if(u*v-dh-dv>best){best=u*v-dh-dv;ex=[a,b,l]}}
 }if(best>=1-1e-6)bad.push([u,v,m,n,...ex,+best.toFixed(2)])}return bad};

// Later diagnostic relaxation. No implication or exhaustiveness claim.
const triallp2 = (p,q,P,Q)=>{let bad=[]; function d(n,r){let t=0;while(n){t+=n%r;n=Math.floor(n/r)}return t};function k(n,r){let t=1,l=0;while(n>=t){n-=t;t*=r;l++}return l};for(let u=1;u<P;u++)for(let v=1;v<Q;v++){let n=Q-v,m=P-u;if(u*v<=d(u,p)+d(v,q)||(u-1)*n/2>k(u,p)+k(v,q)+3)continue;let best=-1e8,ex=[];for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){let U=u-a,V=v-b
 for(let i=0;i<=60;i++){let l=.5*i/60;
 let dh=Math.max(d(U,p),U*Q*(1-l)-k(U,p))+a*Math.max(Q%p,Q*(1-l)-n-1-b,(v-b)*(1-2*l)-1)
 let dv=Math.max(d(V,q),V*P*l-k(V,q))+b*Math.max(P%q,P*l-m-1)
 if(u*v-dh-dv>best){best=u*v-dh-dv;ex=[a,b,l]}}
 }if(best>=1-1e-6)bad.push([u,v,m,n,...ex,+best.toFixed(2)])}return bad};

// Later diagnostic relaxation. No implication or exhaustiveness claim.
const triallp3 = (p,q,P,Q)=>{let bad=[]; function d(n,r){let t=0;while(n){t+=n%r;n=Math.floor(n/r)}return t};function k(n,r){let t=1,l=0;while(n>=t){n-=t;t*=r;l++}return l};for(let u=2;u<P;u++)for(let v=1;v<Q;v++){let n=Q-v,m=P-u;if(u*v<=d(u,p)+d(v,q)||(u-1)*n/2>k(u,p)+k(v,q)+3)continue;let best=-1e8,ex=[];for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){let U=u-a,V=v-b
 for(let i=0;i<=60;i++){let l=.5*i/60;
 let dh=Math.max(d(U,p),U*Q*(1-l)-k(U,p))+a*Math.max(Q%p,Q*(1-l)-n-1,v-Math.max(2*v*l,1))
 let dv=Math.max(d(V,q),V*P*l-k(V,q))+b*Math.max(P%q,P*l-m-2)
 if(u*v-dh-dv>best){best=u*v-dh-dv;ex=[a,b,l]}}
 }if(best>=1-1e-6)bad.push([u,v,m,n,...ex,+best.toFixed(2)])}return bad};

if (require.main === module) {
  for (const [p, q, P, Q] of [[2, 3, 8, 9], [3, 2, 9, 8], [3, 2, 3, 16]]) {
    const rows = triallp3(p, q, P, Q);
    console.log({p, q, P, Q, hits: rows.length, examples: rows.slice(0, 5)});
  }
}
module.exports = {opttriangle, opttr2, triallp, triallp2, triallp3};
