/* Erdős 324: verify finite reductions of the exact local criteria. */

function v(n,p){let a=0;while(n%p===0&&n){n/=p;a++;}return a}
function test(L,p,predict,N){let tested=0,pass=0;for(let m=2;m<=N;m++)for(let n=1;n<m;n++){
 const gcd=(a,b)=>b?gcd(b,a%b):a;if(gcd(m,n)!==1)continue;
 for(let B=0;B<L;B++){
  const vals=new Uint8Array(L);for(let X=0;X<L;X++)if(p!==2||((X-B*m)&1)===0) vals[m*(X**3+B*B*m*m*X+4)%L]=1;
  let got=false;for(let Y=0;Y<L;Y++)if((p!==2||((Y-B*n)&1)===0)&&vals[n*(Y**3+B*B*n*n*Y+4)%L]){got=true;break;}
  if(got!==Boolean(predict(m,n,B,p)))throw Error(JSON.stringify([L,p,m,n,B,got]));
  tested++;pass+=Number(got);
 }
}return {L,p,tested,pass};}
const f2=(m,n,B)=>m%2&&n%2&&B*(m-n)%8===0;
const f3=(m,n,B)=>B%3!==0||((m*n)%3===0?(m*n)%9!==0:((m-n)%3===0||(m+n)%9===0));
function fp(m,n,B,p){if(m*n%p)return true;const t=m%p?n:m;const u=t===m?n:m; // t is divisible by p, u is a unit
 for(let z=0;z<p;z++)if((z**3+(B*u)**2*z+4)%p===0)return true;return false;}

console.log([test(64,2,f2,40),test(81,3,f3,35),test(25,5,fp,18),test(49,7,fp,18),test(169,13,fp,18)]);
