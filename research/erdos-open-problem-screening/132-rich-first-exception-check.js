// Erdős dot 2: exact displacement counts for a rich first fractional square.
// Not a counterexample search and not a counterexample to Erdős–Pach.
function signSurd(a,b){
  // Sign of a+b sqrt(15) using safe integer squares, no floating roots.
  if(!a)return Math.sign(b);
  if(!b||Math.sign(a)===Math.sign(b))return Math.sign(a);
  if(!Number.isSafeInteger(a*a)||!Number.isSafeInteger(15*b*b))
    throw Error('unsafe comparison');
  return a*a>15*b*b?Math.sign(a):Math.sign(b);
}
let sizes=0,differences=0;
for(let M=30;M<=300;M+=30){
  const L=3*M/2,N=7*M*M/2;
  const max=(M-1)**2+(M-1)*(L-1)+(L-1)**2;
  let u=0,v=0,w=0,largest=0;
  for(let i=1-M;i<M;i++)for(let j=1-L;j<L;j++){
    if(!i&&!j)continue;
    const f=(M-Math.abs(i))*(L-Math.abs(j));
    const q=i*i+i*j+j*j;
    if(q>max||q<15/4&&q!==1&&q!==3)throw Error('triangular spectrum');
    if(q===1)u+=f/2;
    if(q===3)v+=f/2;
    if(q===max)largest+=f/2;
    differences++;
  }
  if(largest!==1||max%15!==3)throw Error('rare candidate');
  for(let i=1-M;i<M;i++)for(let j=1-M;j<M;j++){
    const f=(M-Math.abs(i))*(M-Math.abs(j));
    const diag=15*(i*i+j*j);
    if(diag===15)w+=f; // half for unordered pairs and two grids cancel
    if(diag===4*max)throw Error('rare square in square grid');
    const a=15*(2*i+1)**2+60*j*j+1,b=4*j;
    const comp=signSurd(a-60,b);
    if(comp<=0){
      if(a!==16||b!==0||comp===0)throw Error('unwanted cross-grid distance');
      u+=f;
    }
    if(b===0&&a===16*max)throw Error('rare square between copies');
    differences+=2;
  }
  const expected=[3*M*L-2*(M+L)+1+2*M*M-M,3*M*L-4*(M+L)+5,4*M*(M-1)];
  if([u,v,w].some((x,i)=>x!==expected[i]||x<=N))throw Error('richness or count');
  sizes++;
}
console.log({sizes,differences});
