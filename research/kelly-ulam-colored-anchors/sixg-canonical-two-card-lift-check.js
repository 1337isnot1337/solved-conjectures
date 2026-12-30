// Canonical 6g closure: exact local six-cycle / column table and two-card images.
// The argument in the accompanying proof treats arbitrary exterior.
const T=[[1,0],[0,1],[-1,-1]],X=T.flatMap(t=>[t,t.map(x=>-x)]);
const B=[[1,-1],[0,1]],Gadj=[[4,-2],[-2,4]],dot=(a,b)=>a.reduce((z,x,i)=>z+x*b[i],0);
const mv=(A,b)=>A.map(r=>dot(r,b)),tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),assert=(x,m)=>{if(!x)throw Error(m)};
const perms=a=>!a.length?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>j!==i)).map(p=>[v,...p]));
const cycle=p=>{let seen=new Set(),l=[];for(let i=0;i<6;i++)if(!seen.has(i)){let j=i,n=0;do{seen.add(j);n++;j=p[j]}while(j!==i);l.push(n)}return l.sort().join()};
const push=(p,x)=>{let y=Array(6);p.forEach((j,i)=>y[j]=x[i]);return y};
const enc=x=>x.reduce((a,b,i)=>a+(b<<i),0);
const Q=X.map((a,i)=>X.map((b,j)=>12*Number(i===j)-2*dot(a,mv(Gadj,b))));
const D=X.map(a=>X.map(b=>dot(a,mv(B,b))));
const H=E=>{let h=Array.from({length:6},()=>Array(6).fill(0));for(let [i,j] of E)h[i][j]=h[j][i]=1;return h};
const HL=H([[0,5],[1,4],[2,3]]),HR=H([[0,1],[0,2],[0,4],[1,3],[1,5],[2,4],[2,5],[3,4],[3,5]]);
const C=["011000","100100","000110","001001","100001","010010"].map(r=>[...r].map(Number));
const u=[-1,1,2,-2,-1,1],w=[1,-1,0,0,-1,1],s=[0,0,1,-1,-1,1],t=[2,-2,-1,1,-1,1];
assert(D.every((r,i)=>r.every((x,j)=>2*x===u[i]*s[j]+w[i]*t[j])),"dyad");
assert(eq([u,w,s,t].map(x=>dot(x,x)),[12,4,4,12])&&dot(u,w)===0&&dot(s,t)===0,"norms");
assert(eq(mv(HL,w),w)&&eq(mv(HR,t),t.map(x=>-2*x)),"unseen diagonal action");
assert(eq(mv(HL,u),u.map(x=>-x))&&eq(mv(HR,s),Array(6).fill(0)),"visible diagonal action");
assert(eq(mv(C,t),w.map(x=>-3*x))&&eq(mv(tr(C),w),t.map(x=>-x)),"unseen cross action");
assert(eq(mv(C,s),u.map(x=>-x))&&eq(mv(tr(C),u),s.map(x=>-3*x)),"visible cross action");
let ids=C.map(enc),actions=[];
for(let p of perms([0,1,2,3,4,5])){
 if(!["3,3","6"].includes(cycle(p)))continue;
 if(!p.every((_,i)=>p.every((_,j)=>Q[i][p[j]]===Q[j][p[i]])))continue;
 if(!p.every((j,i)=>p.every((l,h)=>HR[j][l]===HR[i][h])))continue;
 let b=C.map(c=>mv(Q,push(p,c)).map(x=>x/12));
 assert(b.every(c=>c.every(x=>x===0||x===1)),"binary");
 let map=b.map(c=>{let k=ids.indexOf(enc(c));return k<0?"n"+enc(c):"c"+k});
 actions.push({p,cycle:cycle(p),map,bt:mv(Q,push(p,t)).map(x=>x/12)})
}
assert(actions.length===4,"complete action list");
assert(eq(actions.map(a=>a.map),[
 ["n48","c1","n3","c3","n12","c5"],
 ["c4","n12","c2","n3","c0","n48"],
 ["c0","n48","c2","n3","c4","n12"],
 ["n12","c5","n3","c3","n48","c1"]]),"action column table");
// Every full-support omission leaves c2,c3, and each permissible action
// exchanges one of them with n3. Hence its full multiplicity is exactly one.
assert(actions.every(a=>a.map.slice(2,4).filter(z=>z==="n3").length===1),"full omission fixes n3 count");
const p2=actions.filter(a=>a.cycle==="6"&&a.map[2]!=="n3"),
      p3=actions.filter(a=>a.cycle==="6"&&a.map[3]!=="n3");
assert(p2.length===1&&p3.length===1,"unique nonfull actions");
const pair=[p2[0],p3[0]],tw=pair.map(a=>a.bt);
assert(eq(tw[0].map((x,i)=>x+tw[1][i]),t.map(x=>-x)),"two target images sum to -t");
// Extend the source coordinate system by the two unique neutral mates n12,n48.
const images=pair.map(a=>{let y=Array(8).fill(0);
 for(let i=0;i<6;i++)if(w[i]){
  let h=a.map[i].startsWith("c")?Number(a.map[i].slice(1)):a.map[i]==="n12"?6:a.map[i]==="n48"?7:-1;
  assert(h>=0,"unexpected mate");y[h]=w[i]
 }return y});
assert(eq(images[0].map((x,i)=>x+images[1][i]),w.map(x=>-x).concat([0,0])),"two source images sum to -w");
assert(images[0][6]!==0&&images[0][7]!==0,"new full invisible vector would have exterior support");
console.log(JSON.stringify({actions,nonfull:pair,tw,images},null,2));

