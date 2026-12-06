// Exact exponent checks, using common scale 3,000,000.
const D = 3_000_000;
const mu = 150, nu = 300, kap = 3;
const vertices = [[509400,509250],[514500,514350],[509400,558000],[514500,558000]];
let overall=Infinity, count=0;
for (const [h,z] of vertices) {
  if ((4*h)%3) throw Error("nonintegral p");
  const p=4*h/3+kap, v=D-h, E=6*(z+mu)-v, rho=E-z+nu;
  if (!(z<E && E<v && rho>0 && rho<z && z-5*mu-rho>0)) throw Error("scale ordering");
  let worst=Infinity;
  for(let mask=0;mask<16;mask++){
    function walk(j,bits,weight) {
      if(j===4){
        const margin=weight-4*D-19*p;
        if(margin<=0)throw Error("nonpositive determinant margin");
        worst=Math.min(worst,margin);count++;return;
      }
      if(mask&(1<<j))walk(j+1,bits,weight+(j===0?v:2*v-E+j*z));
      else for(let k=7;k<=10;k++)if(!(bits&(1<<k))){
        const a = j===0?0:Math.max(0,E-z+(k-j-5)*rho);
        walk(j+1,bits|(1<<k),weight+k*z-a);
      }
    }
    walk(0,0,21*z);
  }
  overall=Math.min(overall,worst);
  console.log({h:h/D,z:z/D,worstNumerator:worst,denominator:D});
}
// Six jet rows for normalized B (degree 3), D (degree 1), and
// four jet rows for B (degree 2), constant D.
const coef = (k,s) => {
  if(k<0)return 0n;
  let a=1n;
  for(let i=1;i<s;i++)a=a*BigInt(k+i)/BigInt(i);
  return k%2?-a:a;
};
const determinant = a => a.length===0 ? 1n :
  a[0].reduce((sum,x,j)=>sum+(j%2?-x:x)*determinant(a.slice(1).map(row=>row.filter((_,i)=>i!==j))),0n);
for(const [a,b,d,r,expect] of [[6,3,1,4,-400],[6,3,0,3,125],[5,3,0,3,80],[5,2,0,2,-104],[5,2,0,3,16],[4,2,0,2,-64]]){
  const row=(u,k)=>[
    ...Array.from({length:b+1},(_,j)=>u?BigInt(k===j):coef(k-j,2)),
    ...Array.from({length:d+1},(_,j)=>u?2n*coef(k-j,2):coef(k-j,4))
  ];
  const mat=[...Array.from({length:r},(_,k)=>row(true,k)),...Array.from({length:b+d+2-r},(_,k)=>row(false,a+1+k))];
  if(determinant(mat)!==BigInt(expect))throw Error("jet system failed");
}
console.log({assignments:count,jetSystems:6,worstNumerator:overall,denominator:D});
