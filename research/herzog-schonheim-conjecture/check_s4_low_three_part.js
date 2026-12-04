// Exact pruning of the S4 branch of Erdős #274 for v3(Q) <= 2. Node.js, no dependencies.
const per=a=>a.length?a.flatMap((x,i)=>per(a.filter((_,j)=>i!==j)).map(q=>[x,...q])):[[]];
function setup(){
const g=per([0,1,2,3]);
const m=(p,q)=>q.map(i=>p[i]);
const map=new Map(g.map((p,i)=>[JSON.stringify(p),i]));const M=g.map(x=>g.map(y=>map.get(JSON.stringify(m(x,y)))));
const powers=g.map((_,i)=>1<<i);
const subs=new Map([[1,[0]]]);for(const [_,h] of subs)for(let i=1;i<24;i++)if(!h.includes(i)){
 let l=[...h,i],seen=new Set(l);
 for(let j=1;j<l.length;j++)for(let k=1;k<l.length;k++){const b=M[l[j]][l[k]];if(!seen.has(b)){seen.add(b);l.push(b)}}
 const mask=l.reduce((z,x)=>z|powers[x],0);if(!subs.has(mask))subs.set(mask,l);
}
const cos={};for(const h of subs.values()){let a=cos[24/h.length]??=new Set();for(let x=0;x<24;x++)a.add(h.reduce((q,y)=>q|powers[M[x][y]],0));}return {g,M,cos,subs};}



const {cos,subs}=setup();
const gcd=(a,b)=>b?gcd(b,a%b):a;
const bits=h=>h.reduce((a,i)=>a|1<<i,0);
const v=(n,p)=>n%p===0?1+v(n/p,p):0;
const factors=(r,a)=>{const out=[];for(let h=1;h<=r;h++)if(r%h===0&&v(h,2)<=1&&v(h,3)<=a-1){const l=r/h,U=v(l,2),V=v(l,3),W=v(l,5);if(Math.max(0,V-W)<=U&&U<=2*(V+W))out.push(h)}return out};

const lcm=(a,b)=>{const gcd=(x,y)=>y?gcd(y,x%y):x;return a/gcd(a,b)*b};
const NMAX=300;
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
  for(const H of subs.values())if(H.length===6){
    const A=bits(H),cap=Array(24).fill(0n);
    const domains=nlist.filter(d=>d!==4).map(d=>({
      d,weight:unit/BigInt(d),
      options:[4,6,8,12,24].flatMap(h=>{
        const r=d/h;
        if((d===6&&h!==6)||(d===8&&h!==h8)||!Number.isInteger(r)||!factors(r,a).length)return [];
        return [...cos[h]].filter(x=>!(x&A)).map(x=>({r,x,w:unit/BigInt(r)}));
      })
    }));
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
      if(!remaining.length)throw Error("Finite pruning did not close the branch");
      const required=remaining.filter(row=>row.weight>slack||row.d===6||row.d===8);
      const candidates=(required.length?required:remaining).slice().sort((a,b)=>a.options.length-b.options.length||a.d-b.d);
      const choice=candidates[0],rest=remaining.filter(row=>row!==choice);
      if(!required.length){
        stats.choiceNodes++;
        visit(rest,slack-choice.weight,depth+1);
      }
      for(const x of choice.options){
        for(let i=0;i<24;i++)if(x.x>>i&1)cap[i]+=x.w;
        const next=rest.map(row=>({...row,options:row.options.filter(y=>{
          if((x.x&y.x)&&gcd(x.r,y.r)===1)return false;
          for(let i=0;i<24;i++)if((y.x>>i&1)&&cap[i]+y.w>unit)return false;
          return true;
        })}));
        visit(next,slack,depth+1);
        for(let i=0;i<24;i++)if(x.x>>i&1)cap[i]-=x.w;
      }
    }
    visit(domains,excess,0);
  }
  return stats;
}
for(const a of [1,2])for(const h of [4,8])console.log(check(a,h));
