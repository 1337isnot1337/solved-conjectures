// Interval certificates for auxiliary monomial supports in the upper residual band.
// Run: node check_cubic_support.js
const Q=(a,b=1)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const sub=([a,b],[c,d])=>[a*d-b*c,b*d];
const mul=([a,b],[c,d])=>[a*c,b*d];
const div=([a,b],[c,d])=>[a*d,b*c];
const sc=(a,x)=>mul(Q(a),x);
const cmp=([a,b],[c,d])=>a*d<b*c?-1:a*d>b*c?1:0;
const max=(a,b)=>cmp(a,b)>0?a:b;
const approx=([a,b])=>Number(a*1000000n/b)/1000000;
const h=Q(1817,10000), v=sub(Q(1),h), eta=Q(1,20000), spare=Q(1,10000);
const masks=[[4,0],[2,1],[1,2],[0,3]], maxM=32;
let overall=Q(100), certificates=0, maxUsed=0;
for(let ip=2620;ip<2840;ip++){
 const p=Q(ip,10000), pr=Q(ip+1,10000), b=sub(Q(1),sc(2,p)), br=sub(Q(1),sc(2,pr)), t=add(div(mul(p,b),v),spare);
 // Sort Taylor weights once at the left endpoint and bottom width.
 let w=[];
 for(let i=0;i<maxM;i++)for(let j=0;j<maxM;j++)w.push(add(sc(i,t),sc(j,v)));
 w.sort(cmp);
 let Ws=Q(0), gains=[];
 for(let n=1;n<=maxM;n++){Ws=add(Ws,w[n-1]);gains.push(add(Ws,sc(n*(n-1)/2,sub(sub(h,eta),t))));}
 for(const [a,bj] of masks){
  const cols=[];
  for(let i=0;i<=maxM;i++)for(let j=0;j<=maxM;j++)if(i<a||j<bj)
    cols.push([add(sc(i,p),sc(j,b)),i,j]);
  cols.sort((z,y)=>cmp(z[0],y[0]));
  let left=Q(0),right=Q(0),best=Q(-100),used=0;
  for(let n=1;n<=maxM;n++){
   const [x,i,j]=cols[n-1];
   left=add(left,x);right=add(right,add(sc(i,pr),sc(j,br)));
   const margin=sub(gains[n-1],max(left,right));
   if(n>=3&&cmp(margin,best)>0){best=margin;used=n;}
  }
  if(cmp(best,Q(0))<=0)throw new Error("no interval certificate at "+ip+" "+a+" "+bj+" "+approx(best));
  overall=cmp(overall,best)<0?overall:best;
  maxUsed=Math.max(maxUsed,used);certificates++;
 }
}
const result={certificates,maxUsed,minMargin:approx(overall)};
if(typeof text==="function")text(result);else console.log(result);
