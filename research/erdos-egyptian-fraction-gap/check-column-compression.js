// Exact checks of the compression witnesses and actual-column Euler expansion.
const Q=(x)=>BigInt(x);
const m=5,s=2,a=1,H=100000,alpha=0.8,constants=[1,2,3,4,5];
const X=m*(1+s*H)+Math.max(...constants),Z1=Math.floor(X**(alpha/4)),Z2=Math.floor(X**(alpha/2));
if(!(H>=X**alpha))throw Error('interval condition');
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function pd(n){const t=[];n=Math.abs(n);for(let p=2;p*p<=n;p++)if(n%p===0){t.push(p);while(n%p===0)n/=p;}if(n>1)t.push(n);return t;}
const forbidden=new Set(pd(m*s*a*2));
for(const c of constants){for(const p of pd(c*(a+c)))forbidden.add(p);}
for(let i=0;i<constants.length;i++)for(let j=0;j<i;j++)for(const p of pd(constants[i]-constants[j]))forbidden.add(p);
const weight=(i)=>i===0?17n:5n;
const B=Math.ceil(4*(constants.length+1)/alpha)+1;
const check=v=>{if(!v)throw Error('invariant');};
let split=0, nonempty=0,prods=0;
for(let u=0;u<H;u++){
 const n=1+s*u,root=[(m*n-a)/s,...constants.map(c=>m*n+c)];
 const ps=root.map(l=>pd(l).filter(p=>!forbidden.has(p)));
 const labels=new Map();
 for(let i=0;i<ps.length;i++)for(const p of ps[i]){check(!labels.has(p));labels.set(p,i);}
 let bound=1n,count=1n;
 for(const [,i] of labels){bound*=weight(i);count+=Q(i===0?16:4)*count;}
 check(count===bound);
 if(labels.size)nonempty++;
 const groups=[],small=[...labels].filter(([p])=>p<=Z1);
 let prod=1, w=1n;
 for(const [p,i] of small){if(prod*p>Z2){groups.push([prod,w]);prod=1;w=1n;}prod*=p;w*=weight(i);}
 groups.push([prod,w]); if(groups.length>1)split++;
 const max=groups.reduce((z,[d,w])=>{check(d<=Z2);prods++;return z>w?z:w;},1n);
 check(groups.length<=B);
 check(bound<=17n**Q(B-1)*max**Q(B));
}
console.log({positions:H,nonempty,split,prods,Z1,Z2,excluded:forbidden.size});
