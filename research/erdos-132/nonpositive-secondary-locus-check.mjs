import assert from "node:assert/strict";
// Erdős #132: exact checks of the nonpositive secondary-locus reduction.
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], C=([a,b])=>[a,-b], M=([a,b],s)=>[s*a,s*b];
const N=([a,b])=>a*a+b*b, eq=(a,b)=>String(a)===String(b);
const F=([a,m,b])=>[N(a)-N(m),N(b)-N(m),...sub(mul(C(a),m),mul(C(m),b))];
const dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),[0,0]);
let normalForms=0,tangentForms=0,spectralPairs=0,axisTies=0,axisGroups=0;
for(let d=1;d<=14;d++)for(let g=-d+1;g<d;g++){
 const e=d*d-g*g;
 const fa=F([[d*d,0],[g*d,0],[g*g,0]]);
 const fb=F([[g*g,0],[g*d,0],[d*d,0]]);
 assert(eq(fa,[e*d*d,-e*g*g,e*g*d,0]));
 assert(eq(fb,[-e*g*g,e*d*d,-e*g*d,0]));
 for(let a=-8;a<=8;a++)for(let b=-8;b<=8;b++){
   const [A,B,C]=fa.map((v,i)=>a*v+b*fb[i]);
   assert(C*(d*d+g*g)+(B-A)*g*d===0);
   assert(A*B+C*C===e**4*a*b);normalForms++;
 }
}
for(let a=-9;a<=9;a++)for(let b=-9;b<=9;b++)for(let v=-9;v<=9;v++){
 if((b-a)%2)continue;
 const w=[(b-a)/2,v], ho=[[ [a,0],w,[0,0] ],[C(w),[-a-b,0],M(w,-1)],[ [0,0],M(C(w),-1),[b,0] ]];
 const cayleyMid=[[0,-2],[0,0],[0,2]],cayleyHigh=[[1,0],[1,0],[1,0]];
 assert(eq(dot(cayleyMid.map(C),ho.map(r=>dot(r,cayleyHigh))),[0,0]));tangentForms++;
}
const rows=new Map();
for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++)for(let c=-4;c<=4;c++)for(let d=-4;d<=4;d++){
 const lead=[a,b], tail=[c,d];if(!N(lead))continue;
 for(const mid of [[0,0],[3,2],[-3,-2],[3,-2],[-3,2],[1,1],[-1,-1]]){
  const p=[lead,mid,tail],U=N(lead),V=N(tail),K=mul(tail,C(lead));
  const k=[U+N(mid)+V,...add(mul(mid,C(lead)),mul(tail,C(mid))),...K].join(",");
  const o=rows.get(k);
  if(o)for(const q of o){
   const UU=N(q[0]),VV=N(q[2]);assert(U*V===UU*VV);assert((U-UU)*(V-VV)<=0);spectralPairs++;
   if(U===UU){assert(eq(mul(p[0],q[2]),mul(p[2],q[0])));axisTies++;
    if(U!==V){assert(eq(mul(p[0],q[1]),mul(p[1],q[0])));axisGroups++;}
   }
  }
  if(o)o.push(p);else rows.set(k,[p]);
 }
}
assert(axisTies>0&&axisGroups>0);
console.log({normalForms,tangentForms,spectralPairs,axisTies,axisGroups});
