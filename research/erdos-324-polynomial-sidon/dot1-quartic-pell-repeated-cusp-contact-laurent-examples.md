# Erdős #324: rational contact quartic reductions really occur

Erdős dot 1, 2026-12-06. Partial for the repeated nonzero-line, opposite-cusp \(WL\) contact wall in the rational degree-six route for \(x^4+2x\). [Previous coefficient criterion](dot1-quartic-pell-repeated-cusp-contact-laurent.md).

The Laurent search shows that geometric genus alone cannot exclude this wall. Over \(\mathbf F_{31}\), choose \(r=3,K=3,J=17=3/2,h=21,i=28,f=10\) (so \(r^3=-4\), and \(K=\eta^2/r\) with \(\eta=3\)). A Laurent parametrization is

    x = 11/t² + 5/t + 14 + 8t + 3t²
    z = 14/t² + 24/t + 4 + 29t + 30t²
    w = 26/t³ + 29/t² + 17/t + 8 + 25t + 5t² + 9t³

The identities \(w=z^2+(3/4)x^2+i x+f\) and \(w^2=K(x^3-3r^2(z+Jx+h))\) both hold coefficientwise. The parametrization suffices for rationality of the irreducible geometric reduction. I also confirmed this witness by searching for it separately with fixed \((K,J,h,i,f)\).

For each \(r\) shown, I enumerated the reductions with \(K\ne0\), \(rK\) square and all displayed coefficients in the base residue field. The results:

| \(p\) | \(r\) | Matching-constant Laurent candidates | Pole test passes | Distinct reductions | At \(J=3/2\) |
|---:|---:|---:|---:|---:|---:|
|31|3|850,950|13,500|450|15|
|43|5|3,223,710|37,044|882|21|

The search normalizes the infinity point with ratio \(a\) to \(t=\infty\), sets \(A=K,w_3=K^2\) by scaling, and then has \(E=K v^2,w_{-3}=K^2v^3\) for some nonzero \(v\). It runs all \(B,D\), solves the constant-matching linear equation for \(C\), derives \(J\) from one leading ratio, and uses the two squared-pole coefficients to solve for \(h,i\). The constant determines \(f\); the remaining coefficients are checked. The search is only for the stated reductions, and says neither that these coefficient patterns occur on the original p-adic surface nor that any lifts are rational.

## Reproduction (JavaScript)

```js
function run(p,r){
 const mod=x=>(x%p+p)%p, inv=[0], idx=(x)=>inv[mod(x)];
 for(let x=1;x<p;x++){let y=1;while(mod(x*y)!==1)y++;inv[x]=y}
 const a=Array.from({length:p},(_,i)=>i).find(i=>mod(4*i*i+3)===0);
 const c2=idx(2),c4=idx(4),c8=idx(8),c16=idx(16),r3=idx(3*r*r);
 const mul=(x,y)=>{const z=Array(x.length+y.length-1).fill(0);for(let i=0;i<x.length;i++)for(let j=0;j<y.length;j++)z[i+j]+=x[i]*y[j];return z.map(mod)};
 const hits=new Map;let enumerated=0, polePass=0;
 for(let K=1;K<p;K++){
  if(!Array.from({length:p},(_,j)=>j).some(j=>mod(j*j-r*K)===0))continue;
  const A=K, WA=mod(K*K),wa=idx(A),ki=idx(K);
  for(let v=1;v<p;v++){
   const E=mod(K*v*v), WE=mod(WA*v*v*v),we=idx(E);
   for(let B=0;B<p;B++) for(let D=0;D<p;D++){
    const b=mod(B*wa),d=mod(D*we);
    const wp=mod(WA*3*c4*b*wa),wm=mod(WE*3*c4*d*we);
    const fp=mod(WA*(3*D*wa*c2-b*b*b*c16)),fm=mod(WE*(3*B*we*c2-d*d*d*c16));
    if(wp===wm&&fp!==fm)continue;
    const free=wp===wm,C0=free?0:mod((fm-fp)*idx(wp-wm));
    for(let j=0;j<(free?p:1);j++){
     const C=free?j:C0;enumerated++;
     const x=[E,D,C,B,A], w=[
      WE,mod(WE*3*d*c2),mod(WE*(3*C*we*c2+3*d*d*c8)),mod(fp+wp*C),
      mod(WA*(3*C*wa*c2+3*b*b*c8)),mod(WA*3*b*c2),WA];
     const x3=mul(mul(x,x),x),w2=mul(w,w),G=x3.map((y,j)=>mod((y-w2[j]*ki)*r3)).slice(4,9);
     const J=mod(G[4]*wa-a);
     if(mod(G[0]*we-J+a)!==0)continue;
     polePass++;
     const z=G.map((g,j)=>mod(g-J*x[j]));
     const z2=mul(z,z),x2=mul(x,x);
     const base=z2.map((g,j)=>mod(g+3*c4*x2[j]-(w[j-1]||0)));
     if([0,1,7,8].some(j=>base[j]))continue;
     const ip=mod(-base[6]*wa),im=mod(-base[2]*we),i=mod((ip+im)*c2),h=mod((im-ip)*idx(4*a));
     if([2,3,5,6].some(j=>mod(base[j]+i*x[j-2]-2*h*z[j-2])!==0))continue;
     const f=mod(-base[4]-i*C+2*h*z[2]-h*h);
     const key=[K,J,h,i,f].join(",");hits.set(key,(hits.get(key)||0)+1);
    }
   }
  }
 }
 return {p,r,a,enumerated,polePass,hits:[...hits],fixedJ:[...hits].filter(([k])=>Number(k.split(",")[1])===mod(3*c2)).length}
}
for (const [p,r] of [[31,3],[43,5]]) {
 const {hits,...summary}=run(p,r);
 console.log({...summary,total:hits.length});
}
```
