// Erdős #132: exact narrow-chain turn and nested-shell obstruction checks.
import assert from 'node:assert/strict';
const d2=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
const det=([x,y],[z,w])=>x*w-y*z;
const sub=([x,y],[u,v])=>[x-u,y-v];
let models=0, turns=0, edges=0, charges=0, deleted=0, nested=0;
for(let q=8;q<=88;q+=2){
  const P=[[0,0]],A=[0];
  for(let j=1;2*j<=q;j++){
    const [x,y]=P.at(-1);P.push([x+q*q-j*j,y+2*q*j]);A.push(A.at(-1)+q*q+j*j);
  }
  for(const scale of [1,2,3,5,8,13,21,34]){
    const T=scale*q*q,bins=new Map();
    for(let i=0;i<P.length;i++){const k=Math.floor(2*A[i]/T);if(!bins.has(k))bins.set(k,[]);bins.get(k).push(i);}
    const keep=new Set();
    for(const v of bins.values()){keep.add(v[0]);keep.add(v.at(-1));}
    deleted+=P.length-keep.size;
    const use=Array(P.length).fill(0);
    for(const i of keep)for(const j of keep)if(j>i&&d2(P[i],P[j])<=T*T){
      edges++;assert.ok(A[j]-A[i]<=2*T);
      if(j===i+1)continue;
      const U=sub(P[i+1],P[i]), V=sub(P[j],P[i+1]);
      assert.ok(det(U,V)>0);
      for(let h=i+1;h<j;h++){use[h]++;charges++;}
    }
    assert.ok(Math.max(...use)<=100);turns+=use.filter(x=>x>0).length;models++;
  }
}
for(const T of [2,4,8,16,32,64])for(const m of [9,15,25,41]){
  const h=4*T,m2=m*m;
  const A=Array.from({length:m+2},(_,i)=>[h*i,h*i*i]);
  const e=A.at(-1),f=A[0];
  const cap=[h*(m+1),h*(m+1)*(m+1)+h*m2*4];
  const B=A.slice(1,-1).map(([x,y])=>[x,y+T]);
  for(const r of B){
    const j=r[0]/h;
    assert.ok(det(sub(A[j+1],A[j]),sub(r,A[j]))>0);
    assert.ok(det(sub(cap,f),sub(r,f))<0);
    assert.equal(d2(r,A[j]),T*T);
    assert.ok(j>0&&j<A.length-1&&r[1]>A[j][1]);
    nested++;
  }
  const tiny=[[h/2,h],[h/2,h+1]];
  for(const r of tiny){
    assert.ok(det(sub(A[1],f),sub(r,f))>0);
    assert.ok(det(sub(cap,f),sub(r,f))<0);
    for(let j=1;j<=m;j++)assert.ok(r[1]>h*(j-j*j)+T);
  }
  const P=[...A,cap,...B,...tiny];let count=0;
  for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)if(d2(P[i],P[j])<=T*T)count++;
  assert.equal(count,m+1);
  assert.ok(e[0]===cap[0]&&e[1]>m*T);
}
assert.ok(deleted>0&&charges>0);console.log(JSON.stringify({models,turns,edges,charges,deleted,nested}));
