// Exact small graph and allocation checks; displayed moment ratios use floats.
function check(G,d,K,T) {
 if(G<3*d-2||d<2||T<0||T>d*K)throw Error("parameters");
 let largest=-1,blocks=0;
 for(let g=0;g<G;g++)for(let h=g+1;h<G;h++){
  let count=0;for(let s=0;s<G;s++)if((g-s+G)%G<d&&(h-s+G)%G<d)count++;
  const dist=h-g,edge=d<=dist&&dist<=G-d;
  if(edge&&count)throw Error("edge occupied");
  largest=Math.max(largest,count);
 }
 if(largest!==d-1)throw Error("overlap");
 if(G<=15)for(let mask=0;mask<1<<G;mask++){
  const I=[];for(let i=0;i<G;i++)if(mask>>i&1)I.push(i);
  const ind=I.every((j,i)=>I.slice(i+1).every(k=>k-j<d||k-j>G-d));
  if(ind){if(I.length>d)throw Error("independence");blocks++}
 }
 let tested=0;
 if(K<=10)for(let q=0;q<=d*K;q++){
  // Direct integer allocation DP for min ordered pairs with at most d groups.
  let dp=Array(q+1).fill(Infinity);dp[0]=0;
  for(let j=0;j<d;j++){
   const nx=Array(q+1).fill(Infinity);
   for(let s=0;s<=q;s++)for(let l=0;l<=K&&l<=s;l++)nx[s]=Math.min(nx[s],dp[s-l]+l*(l-1));
   dp=nx;
  }
  const m=Math.floor(q/d),z=q%d;
  if(dp[q]!==d*m*(m-1)+2*m*z)throw Error("min allocation");
  tested++;
 }
 const t=T/d,m=Math.floor(t),H=m*(m-1)+2*m*(t-m);
 const C=(K/(K-1))*G*d*H/(T*T);
 return {G,d,K,T,independentMasks:blocks,allocations:tested,C,cross:G*(d-1)/(d*d)};
}
for(const a of [[7,3,8,16],[11,3,9,22],[15,4,8,21],[26,7,5000,3100],[145,39,10000,200000]])console.log(check(...a));
