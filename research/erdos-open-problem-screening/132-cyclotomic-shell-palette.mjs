// Erdős dot 2. Exact #132 cyclotomic shell-palette diagnostics.
// All equality decisions are polynomial reductions over Z, not floating point.
import assert from 'node:assert/strict';

function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
const phi=new Map([[1,[-1,1]]]);
function quotient(a,b){
  a=a.slice();const q=Array(a.length-b.length+1).fill(0);
  for(let i=a.length-1;i>=b.length-1;i--){
    const j=i-b.length+1,c=a[i];q[j]=c;
    for(let h=0;h<b.length;h++)a[j+h]-=c*b[h];
  }
  assert.ok(a.every(x=>x===0));return q;
}
function Phi(n){
  if(phi.has(n))return phi.get(n);
  let a=Array(n+1).fill(0);a[0]=-1;a[n]=1;
  for(let i=1;i<n;i++)if(n%i===0)a=quotient(a,Phi(i));
  phi.set(n,a);return a;
}
function monomials(n){
  const p=Phi(n),d=p.length-1,M=[];
  for(let a=0;a<n;a++){
    if(a<d)M.push(Array.from({length:d},(_,j)=>+(j===a)));
    else{
      const prev=M.at(-1),c=prev.at(-1);
      M.push(p.slice(0,-1).map((p,j)=>(j?prev[j-1]:0)-c*p));
    }
  }
  return M;
}
const P=[];
for(let a=-3;a<=3;a++)for(let b=-2;b<=2;b++)if(a||b)P.push([a,b]);
const mod=(a,n)=>(a%n+n)%n;
let models=0,pairs=0,labels=0,unequalTies=0,goodPairChecks=0;
for(const k of [11,13,25,27,49,55,81,99,105,125,143,169,243]){
  const n=3*k/gcd(k,3),M=monomials(n),d=Phi(n).length-1,D=gcd(k,105);
  const power=i=>M[mod(i,n)];
  for(const witness of [false,true]){
    // t=1/R. Compute 3*t as either 3 or 2(z+z^-1)-(z^4+z^-4).
    const T=Array(d).fill(0);
    const add=(v,c,m)=>{for(let j=0;j<d;j++)v[j]+=c*power(m)[j];};
    if(witness)for(const [i,c] of [[1,2],[-1,2],[4,-1],[-4,-1]])add(T,c,i*n/k);
    else T[0]=3;
    const bad=new Set((witness?[1,-1,4,-4]:[0]).map(i=>mod(i,k/D)));
    const all=new Map(), good=new Map();let starts=0;
    for(let i=0;i<k;i++){
      const ii=i*n/k, eligible=i%(k/D)!==0&&!bad.has(i%(k/D));
      for(const [a,b] of P){
        const q=a*a+3*b*b, out=T.map(c=>c*q);
        // sqrt(-3)=1+2*omega. Label is 3*t*|p|^2-3*(bar(p)*z^i+p*z^-i).
        add(out,-3*(a-b),ii);add(out,6*b,ii+n/3);
        add(out,-3*(a+b),-ii);add(out,-6*b,-ii+n/3);
        const key=out.join(',');
        if(all.has(key)&&all.get(key)!==q)unequalTies++;
        else all.set(key,q);
        if(eligible){
          if(!good.has(key))good.set(key,[]);
          good.get(key).push([i,a,b]);starts++;
        }
        pairs++;
      }
    }
    for(const L of good.values()){
      assert.ok(L.length<=2*D);
      const [i]=L[0], seen=new Set();
      for(const [j] of L){
        assert.ok(mod(i-j,k/D)===0||mod(i+j,k/D)===0);
        assert.ok(!seen.has(j));seen.add(j);goodPairChecks++;
      }
    }
    assert.ok(starts>=(k-5*D)*P.length);
    assert.ok(good.size*2*D>=starts);
    labels+=all.size;models++;
  }
}
assert.ok(unequalTies>0);
console.log(JSON.stringify({models,pairs,labels,unequalTies,goodPairChecks}));
