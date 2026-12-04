// Exterior-only necessary relaxation. Expected outcome: OPEN, not a certificate of a coset partition. See the associated note.

const gcd=(a,b)=>b?gcd(b,a%b):a;
const v=(n,p)=>n%p?0:1+v(n/p,p);
const smooth=n=>n===2**v(n,2)*3**v(n,3)*5**v(n,5);
function checkX(N,cap=90000,mandatory=[192,320]) {
 const decom=(r,isCross)=>{const a=v(r,2),b=v(r,3),c=v(r,5),out=[];
  if(!smooth(r)||[2,3,5].filter(p=>r%p===0).length<2)return out;
  for(let j=isCross?1:0;j<=b;j++)for(let k=0;k<=c;k++){
   if(a<Math.max(0,b-j-(c-k))||a>2*(b-j+c-k))continue;
   const t=3**j*5**k,l=r/t;
   if(gcd(l,6)===1||gcd(l,10)===1)continue;
   out.push({t,l,r});
  }
  return out;
 };
 const rows=[];
 for(let d=1;d<=N;d++){
  const opts=[];
  for(const [h,mask,cross] of [[32,3,false],[64,1,false],[64,2,false],[16,3,true],[32,1,true],[32,2,true]])if(d%h===0)for(const t of decom(d/h,cross))opts.push({...t,mask});
  if(opts.length)rows.push({d,opts});
 }
 const L=(a,b)=>a/gcd(a,b)*b,U=[836n,144n,...rows.map(e=>BigInt(e.d))].reduce(L,1n);
 // h/d weights all denominators divide d. Include all formula row denominators as well.
 let unit=U;
 const base=[];
 for(let d=1;d<=N;d++){
  if(d%32===0){const r=d/32,a=v(r,2),j=v(r,3),k=v(r,5);if(smooth(r)&&a<=1+2*(j+k)&&[2,3,5].filter(p=>r%p===0).length>=2)base.push(r);}
  if(d%48===0){const q=d/48;if(q===2*3**v(q,3)&&v(q,3)>=1||q===3**v(q,3)*5**v(q,5)&&v(q,3)>=1&&v(q,5)>=1)base.push(3*q);}
 }
 for(const z of base)unit=L(unit,BigInt(z));
 const wt=r=>unit/BigInt(r);
 const tail=2655n*wt(836)-9n*wt(4)+wt(12)+wt(24)-base.reduce((S,z)=>S+wt(z),0n);
 const pts=[[],[]];let nodes=0;
 const poss=(z,i)=>pts[i].every(x=>gcd(z.t,x.t)>1||gcd(z.l,x.l)>1)&&pts[i].reduce((S,u)=>S+wt(u.r),wt(z.r))<=unit;
 const avail=o=>(!(o.mask&1)||poss(o,0))&&(!(o.mask&2)||poss(o,1));
 const forced=new Set(mandatory);
 function dfs(rr,path){
  if(++nodes>cap)throw Error(JSON.stringify({cap,nodes,path}));
  const rr2=[];let total=2n*tail;const amounts=pts.map(A=>A.reduce((s,z)=>s+wt(z.r),0n)); const possible=amounts.map(a=>a+2n*tail);
  total+=amounts[0]+amounts[1];
  for(const row of rr){
   const opts=row.opts.filter(avail);
   if(!opts.length){if(forced.has(row.d))return;continue;}
   let best=0n,p1=0n,p2=0n;
   for(const o of opts){
    const z=wt(o.r), sum=z*BigInt(o.mask===3?2:1);
    if(sum>best)best=sum;if(o.mask&1&&z>p1)p1=z;if(o.mask&2&&z>p2)p2=z;
   }
   possible[0]+=p1;possible[1]+=p2;total+=best;
   rr2.push({...row,opts,best});
  }
  if(total<2n*unit||possible[0]<unit||possible[1]<unit)return;
  if(!rr2.length)throw Error(JSON.stringify({open:true,nodes,path,tail:Number(tail)/Number(unit)}));
  const slack=total-2n*unit,cost=r=>r.opts.length*((forced.has(r.d)||r.best>slack)?1:10000);
  const a=rr2.reduce((x,y)=>cost(x)<cost(y)?x:cost(x)>cost(y)?y:x.d<y.d?x:y), left=rr2.filter(r=>r!==a);
  if(!forced.has(a.d)&&a.best<=slack)dfs(left,path);
  for(const o of a.opts){
   for(let i=0;i<2;i++)if(o.mask&(1<<i))pts[i].push(o);
   dfs(left,[...path,[a.d,o]]);
   for(let i=0;i<2;i++)if(o.mask&(1<<i))pts[i].pop();
  }
 }
 dfs(rows,[]);return nodes;
}
for(const cutoff of [850,2000,6000,15000])try{
 console.log({cutoff,closedNodes:checkX(cutoff)});
}catch(e){
 const r=JSON.parse(e.message);
 console.log({cutoff,open:r.open===true,nodes:r.nodes,tail:r.tail,placements:r.path.length});
}
