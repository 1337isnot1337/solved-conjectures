// Exact V4 and D8 check for Erdős #274 at quotient 3-part 3. Node.js.
const per=a=>a.length?a.flatMap((x,i)=>per(a.filter((_,j)=>i!==j)).map(q=>[x,...q])):[[]];
function setup(B){
const g=(B==="V4"?[0,1,2,3]:[0,1,2,3,4,5,6,7]);
const m=(x,y)=>B==="V4"?x^y:(((x%4+(x>=4?-(y%4):y%4)+4)%4)+4*((x>=4)^(y>=4)));
const map=new Map(g.map((p,i)=>[JSON.stringify(p),i]));const M=g.map(x=>g.map(y=>map.get(JSON.stringify(m(x,y)))));
const powers=g.map((_,i)=>1<<i);
const subs=new Map([[1,[0]]]);for(const [_,h] of subs)for(let i=1;i<g.length;i++)if(!h.includes(i)){
 let l=[...h,i],seen=new Set(l);
 for(let j=1;j<l.length;j++)for(let k=1;k<l.length;k++){const b=M[l[j]][l[k]];if(!seen.has(b)){seen.add(b);l.push(b)}}
 const mask=l.reduce((z,x)=>z|powers[x],0);if(!subs.has(mask))subs.set(mask,l);
}
const cos={};for(const h of subs.values()){let a=cos[g.length/h.length]??=new Set();for(let x=0;x<g.length;x++)a.add(h.reduce((q,y)=>q|powers[M[x][y]],0));}return {g,M,cos,subs};}




const gcd=(a,b)=>b?gcd(b,a%b):a;
const bits=h=>h.reduce((a,i)=>a|1<<i,0);
const v=(n,p)=>n%p===0?1+v(n/p,p):0;
const factors=(r,k)=>{const out=[];for(let h=1;h<=r;h++)if(r%h===0&&v(h,2)<=k&&v(h,3)<=1){const l=r/h,U=v(l,2),V=v(l,3),W=v(l,5);if(Math.max(0,V-W)<=U&&U<=2*(V+W))out.push(h)}return out};

const lcm=(a,b)=>{const gcd=(x,y)=>y?gcd(y,x%y):x;return a/gcd(a,b)*b};
const NMAX=120;
function check(B){
 const {cos,subs,g}=setup(B), size=g.length,k=B==="V4"?2:1;
  const nlist=[];
  for(let d=2;d<=NMAX;d++){
    const u=v(d,2),j=v(d,3),w=v(d,5);
    if(2**u*3**j*5**w===d&&u>=1&&u<=4+2*(j+w)&&j<=u+w&&d!==2&&!(u===1&&j===0&&w>0))
      nlist.push(d);
  }
  const unit=[1672,28,8,...nlist].map(BigInt).reduce(lcm,1n);
  const excess=3015n*(unit/1672n)-unit/2n-3n*(unit/28n)-unit/8n-unit;
  const stats={B,nodes:0,contradictions:0,choiceNodes:0,deepest:0};
  // In D8 the point stabilizer is a reflection (not the central rotation).
  // All four reflections are conjugate under automorphisms, so s suffices.
  const Hs=[...subs.values()].filter(H=>H.length===size/4&&(B==="V4"||H.includes(4)));
  for(const H of Hs){
    const A=bits(H),cap=Array(size).fill(0n), used=Array.from({length:size},()=>[]);
    const domains=nlist.filter(d=>d!==4).map(d=>({
      d,weight:unit/BigInt(d),
      options:[2,4,8].filter(h=>h<=size).flatMap(h=>{
        const r=d/h;
        if(!Number.isInteger(r)||!factors(r,k).length)return [];
        return [...cos[h]].filter(x=>!(x&A)).map(x=>({r,x,w:unit/BigInt(r),points:Array.from({length:size},(_,i)=>i).filter(i=>x>>i&1)}));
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
      return true;
    }
    function visit(rows,slack,depth){
      stats.nodes++;stats.deepest=Math.max(depth,stats.deepest);
      const remaining=[];
      for(const row of rows){
        if(row.options.length)remaining.push(row);
        else {
          
          slack-=row.weight;
        }
      }
      if(slack<0n){stats.contradictions++;return;}
      if(!remaining.length)throw Error('Finite pruning did not close the branch');
      const required=remaining.filter(row=>row.weight>slack);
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
for(const B of ["V4","D8"])console.log(check(B));
