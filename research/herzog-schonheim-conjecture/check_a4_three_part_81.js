// Exact A4 branch checker for Erdős #274, quotient 3-part at most 81. Node.js, no dependencies.
const per=a=>a.length?a.flatMap((x,i)=>per(a.filter((_,j)=>i!==j)).map(q=>[x,...q])):[[]];
function setup(){
const g=per([0,1,2,3]).filter(p=>p.reduce((a,x,i)=>a+p.slice(i+1).filter(y=>y<x).length,0)%2===0);
const m=(p,q)=>q.map(i=>p[i]);
const map=new Map(g.map((p,i)=>[JSON.stringify(p),i]));const M=g.map(x=>g.map(y=>map.get(JSON.stringify(m(x,y)))));
const powers=g.map((_,i)=>1<<i);
const subs=new Map([[1,[0]]]);for(const [_,h] of subs)for(let i=1;i<12;i++)if(!h.includes(i)){
 let l=[...h,i],seen=new Set(l);
 for(let j=1;j<l.length;j++)for(let k=1;k<l.length;k++){const b=M[l[j]][l[k]];if(!seen.has(b)){seen.add(b);l.push(b)}}
 const mask=l.reduce((z,x)=>z|powers[x],0);if(!subs.has(mask))subs.set(mask,l);
}
const cos={};for(const h of subs.values()){let a=cos[12/h.length]??=new Set();for(let x=0;x<12;x++)a.add(h.reduce((q,y)=>q|powers[M[x][y]],0));}return {g,M,cos,subs};}



const {cos,subs}=setup();
const gcd=(a,b)=>b?gcd(b,a%b):a;
const bits=h=>h.reduce((a,i)=>a|1<<i,0);
const v=(n,p)=>n%p===0?1+v(n/p,p):0;
const factors=(r,a)=>{const out=[];for(let h=1;h<=r;h++)if(r%h===0&&v(h,2)<=2&&v(h,3)<=a-1){const l=r/h,U=v(l,2),V=v(l,3),W=v(l,5);if(Math.max(0,V-W)<=U&&U<=2*(V+W))out.push(h)}return out};

const lcm=(a,b)=>{const gcd=(x,y)=>y?gcd(y,x%y):x;return a/gcd(a,b)*b};
const NMAX=800;
function geometry(){
 const Hs=[...subs.values()].filter(H=>H.length===3);
 if(Hs.length!==4)throw Error("Unexpected Sylow 3 count");
 function allowed(h,busy){return [...cos[h]].filter(m=>!(m&busy));}
 const A=bits(Hs[0]);
 for(const E of allowed(6,A))for(const F of allowed(4,A|E))
   if(allowed(4,A|E|F).length)throw Error("Index-4 coset misses both anchors and the four-index slice");
 // Missing 6 forces 16,18,20; all three respective relative indices (4,3,5) are coprime.
 for(const D of allowed(4,A))for(const E of allowed(6,A|D))
   if(allowed(4,A|D|E).length)throw Error("Three mutually disjoint projections after the anchor");
}
geometry();
function check(a,h8){
  const nlist=[];
  for(let d=2;d<=NMAX;d++){
    const u=v(d,2),j=v(d,3),w=v(d,5);
    if(2**u*3**j*5**w===d&&j<=u+w+a-1&&
      (d===4||(u>=1&&j>=1&&u<=4+2*(j-1+w))||(u>=3&&u<=4+2*(j+w))))
      nlist.push(d);
  }
  const unit=[4,836*6,836*12,28*3**a,...nlist].map(BigInt).reduce(lcm,1n);
  const excess=unit/4n+3015n*(unit/5016n)+2655n*(unit/10032n)-9n*(unit/BigInt(28*3**a))-unit;
  const stats={a,h8,nodes:0,contradictions:0,choiceNodes:0,deepest:0};
  const Hs=[...subs.values()].filter(H=>H.length===3);
  if(Hs.length!==4)throw Error('Unexpected number of point stabilizers');
  for(const H of Hs.slice(0,1)){
    const A=bits(H),cap=Array(12).fill(0n), used=Array.from({length:12},()=>[]);
    const domains=nlist.filter(d=>d!==4).map(d=>({
      d,weight:unit/BigInt(d),
      options:[4,6,12].flatMap(h=>{
        const r=d/h;
        if((d===6&&h!==6)||(d===8&&h!==h8)||!Number.isInteger(r)||!factors(r,a).length)return [];
        return [...cos[h]].filter(x=>!(x&A)).map(x=>({r,x,w:unit/BigInt(r),points:Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1)}));
      })
    }));
    function halfCompatible(active,r){
      const list=[...active,r]; let z=list.indexOf(2);
      while(z!==-1){
        list.splice(z,1);
        if(list.some(x=>x%2))return false;
        for(let i=0;i<list.length;i++) list[i]/=2;
        z=list.indexOf(2);
      }
      for(let i=0;i<list.length;i++)for(let j=i+1;j<list.length;j++)
        if(gcd(list[i],list[j])===1)return false;
      if(list.includes(3)&&list.some(x=>x>3&&x===3**v(x,3))){
        const d=list.filter(x=>x!==3&&x%3===0&&x%9!==0);
        if(d.reduce((s,x)=>s+unit/BigInt(x),0n)*3n>unit)return false;
        if(d.some(x=>x/3===2**v(x/3,2))&&d.some(x=>x>3&&x/3===5**v(x/3,5)))return false;
      }
      return true;
    }
    function visit(rows,slack,depth){
      stats.nodes++;stats.deepest=Math.max(depth,stats.deepest);
      const remaining=[];
      for(const row of rows){
        if(row.options.length)remaining.push(row);
        else {
          if(row.d===6||row.d===8){stats.contradictions++;return;}
          slack-=row.weight;
        }
      }
      if(slack<0n){stats.contradictions++;return;}
      if(!remaining.length)throw Error('Finite pruning did not close the branch');
      const required=remaining.filter(row=>row.weight>slack||row.d===6||row.d===8);
      const candidates=(required.length?required:remaining).slice().sort((a,b)=>(a.options.length+1)*a.d-(b.options.length+1)*b.d||a.d-b.d);
      const choice=candidates[0],rest=remaining.filter(row=>row!==choice);
      if(!required.length){
        stats.choiceNodes++;
        visit(rest,slack-choice.weight,depth+1);
      }
      for(const x of choice.options){
        for(const i of x.points){cap[i]+=x.w;used[i].push(x.r);}
        const next=rest.map(row=>({...row,options:row.options.filter(y=>{
          if((x.x&y.x)&&gcd(x.r,y.r)===1)return false;
          for(const i of y.points)if(cap[i]+y.w>unit||!halfCompatible(used[i],y.r))return false;
          return true;
        })}));
        visit(next,slack,depth+1);
        for(const i of x.points){cap[i]-=x.w;used[i].pop();}
      }
    }
    visit(domains,excess,0);
  }
  return stats;
}
for(const a of [1,2,3,4])console.log(check(a,4));
