import assert from "node:assert/strict";
// Erdős #132: a realized cubic root-profile cycle, not a counterexample.
// Exact arithmetic in Q(omega) with omega^2+omega+1=0.
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
function R(a,b=0n,d=1n){a=BigInt(a);b=BigInt(b);d=BigInt(d);if(d<0n){a=-a;b=-b;d=-d;}
 const g=gcd(gcd(a,b),d);return [a/g,b/g,d/g];}
const plus=([a,b,d],[c,e,f])=>R(a*f+c*d,b*f+e*d,d*f);
const neg=([a,b,d])=>R(-a,-b,d),sub=(v,w)=>plus(v,neg(w));
const mul=([a,b,d],[c,e,f])=>R(a*c-b*e,a*e+b*c-b*e,d*f);
const conj=([a,b,d])=>R(a-b,-b,d), norm=x=>mul(x,conj(x));
function inv(x){const [a,b,d]=norm(x);assert(a!==0n&&b===0n);return mul(conj(x),R(d,0,a));}
const div=(x,y)=>mul(x,inv(y)), z=()=>R(0), nz=e=>e[0]!==0n||e[1]!==0n;
const key=x=>x.toString(), same=(a,b)=>key(a)===key(b);
const conv=(a,b)=>{const c=Array.from({length:a.length+b.length-1},z);
for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=plus(c[i+j],mul(a[i],b[j]));return c;};
const star=a=>[...a].reverse().map(conj);
const sig=a=>conv(a,star(a));
const val=(a,t)=>[...a].reverse().reduce((v,x)=>plus(mul(v,t),x),z());
const one=R(1),two=R(2);
const w=[one,R(0,1),R(-1,-1)], roots=w.map(x=>div(x,two));
const infl=w.map(e=>[neg(e),two]),outfl=infl.map(star);
const triangles=[], ds=[], fs=[];
for(let i=0;i<3;i++){
 const j=(i+2)%3,k=(i+1)%3,h=outfl[i];
 const p=conv(infl[i],outfl[j]), r=star(p);
 const lambda=div(val(p,roots[k]),val(r,roots[k]));
 assert(same(norm(lambda),one));
 const f=conv(h,p),g=conv(h,r.map(x=>mul(lambda,x)));
 assert(same(sig(f),sig(g)));
 const d=f.map((x,j)=>sub(x,g[j]));
 const cp=inv(conj(roots[k]));
 assert(!nz(val(d,roots[k]))&&!nz(val(d,cp)));
 assert(nz(val(f,one))&&nz(val(g,one))&&nz(val(d,one)));
 fs.push(f);ds.push(d);triangles.push([[z(),z(),z(),z()],f,g]);
}
for(let i=0;i<3;i++)assert(same(sig(ds[i]).map(x=>mul(R(7),x)),sig(fs[(i+1)%3]).map(x=>mul(R(3),x))));
const inner=fs.map(f=>key(norm(val(f,one))));
const small=ds.map(d=>key(norm(val(d,one))));
assert(inner.join(";")==="7,0,1;49,0,1;343,0,1");
assert(small.join(";")==="21,0,1;147,0,1;3,0,1");
// Search a tiny list of exact widely separated constant translations.
let sol=null, pairs=0;
outer: for(let a=1;a<=8;a++)for(let b=1;b<=8;b++)for(let c=4;c<=12;c++){
 const shifts=[z(),R(10000,10000*a),R(10000*c,10000*b)];
 const P=triangles.flatMap((T,i)=>T.map(p=>p.map((x,j)=>j===0?plus(x,shifts[i]):x)));
 const labels=new Map();let bad=false;let crossProfiles=0;
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
    const diff=P[i].map((x,k)=>sub(x,P[j][k]));
    const S=sig(diff),D=key(norm(val(diff,one))),K=key(S);pairs++;
    if(Math.floor(i/3)!==Math.floor(j/3)){
       if(fs.some(f=>{const V=sig(f);return S.every((x,k)=>same(mul(x,V[3]),mul(V[k],S[3])));}))bad=true;
       crossProfiles++;
    }
    if(labels.has(D)&&labels.get(D)!==K){bad=true;continue;}
    if(!labels.has(D))labels.set(D,K);
 }
 if(bad||labels.size!==33)continue;
 // Triangle inequality, with |a+b*omega| <= |a|+|b|, certifies no cross collisions.
 for(let i=0;i<3;i++)for(let j=0;j<i;j++){
    assert(norm(sub(shifts[i],shifts[j]))[0]>1000000n);
    for(const p of [...triangles[i],...triangles[j]]){
       const cap=p.reduce((s,[x,y,d])=>{const u=(x<0n?-x:x)+(y<0n?-y:y);return s+(u+d-1n)/d;},0n);
       assert(cap<100n);
    }
 }
 assert(crossProfiles===27);sol=[a,b,c];break outer;
}
assert(sol!==null);
console.log({sol,pairs,inner,small,profileCycle:3});
