// Run with Node. Exact checks of the residual-strip transversality margin.
const assert = x => { if (!x) throw Error("failed"); };
const B=100000n;
const eta=5n, lambda=600n;
let n=0, min=1000000n;
for(let h=18170n;h<=18600n;h++){
  // p <= 1.5h + 0.0003, keeping half units exactly.
  const p2=3n*h+60n;
  const twiceMargin=2n*(28n*(h-eta)-3n*B-27n*lambda)-7n*p2;
  assert(twiceMargin>=2850n);
  if(twiceMargin<min)min=twiceMargin;
  n++;
}
assert(min===2850n);
for(let a=5n;a<=30n;a++) for(let b=a+1n;b<=31n;b++)
  for(let c=b+1n;c<=32n;c++){
    const sum=a+b+c;
    assert(sum>=18n);
    assert(2n*(sum-3n)-3n===27n+2n*(sum-18n));
    n++;
  }
console.log({checks:n,minMargin:Number(min)/Number(2n*B)});
