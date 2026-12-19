// Exact transition arithmetic for quadratic-auxiliary.md.
// Run: node check_quadratic_transition.js
const q = (a,b=1) => [BigInt(a),BigInt(b)];
const add = ([a,b],[c,d]) => [a*d+b*c,b*d];
const neg = ([a,b]) => [-a,b];
const sub = (x,y) => add(x,neg(y));
const mul = ([a,b],[c,d]) => [a*c,b*d];
const div = ([a,b],[c,d]) => c>0n ? [a*d,b*c] : [-a*d,-b*c];
const cmp = ([a,b],[c,d]) => a*d < b*c ? -1 : a*d > b*c ? 1 : 0;
const lt = (x,y) => cmp(x,y)<0;
const min = (x,y) => lt(x,y)?x:y;
const max = (x,y) => lt(x,y)?y:x;
const c = (k,x) => mul(q(k),x);
function assert(x) { if(!x) throw new Error("failed exponent check"); }
const k=q(1,1000000), delta=q(1,1000);
let checks=0;
for(let i=0;i<=1500;i++) {
  const beta=add(q(15,4),q(i,30000));
  const a=div(sub(c(2,beta),q(4)),q(3));
  const b=sub(c(2,beta),q(3));
  const lo=div(sub(q(1),c(2,k)),add(a,b));
  const hi=div(add(q(1),c(16,k)),sub(q(15),c(8,a)));
  const plo=sub(div(sub(q(15),b),add(c(8,b),q(15))),k);
  const phi=add(mul(a,hi),k);
  assert(lt(q(172,1000),lo) && lt(hi,q(186,1000)));
  assert(lt(q(2005,10000),plo) && lt(phi,q(223,1000)));
  for(const h of [lo, hi]) {
    const t=sub(h,delta), v=sub(q(1),h);
    const last=max(c(7,t),add(v,c(3,t)));
    const next=min(min(c(8,t),add(v,c(4,t))),c(2,v));
    assert(lt(last,next));
    const p=add(mul(a,h),k);
    const margin=sub(sub(sub(c(30,h),c(15,p)),q(2)),c(34,delta));
    assert(lt(q(34,1000),margin));
    for(const pp of [plo,phi]) {
      assert(lt(div(sub(q(1),c(2,pp)),q(4)), t));
      assert(lt(add(h,c(3,pp)),q(1)) && lt(q(1),c(5,pp)));
      assert(lt(add(q(1),c(3,h)),c(8,pp)));
      checks++;
    }
  }
}
if(typeof text==="function") text({settings:1501,corner_checks:checks});
else console.log({settings:1501,corner_checks:checks});
