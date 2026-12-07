// Exact finite check of the weighted carry cover inequality.
const thresholds=[1n,2n,3n,5n];
let checked=0, exposed=0;
for(let len=1;len<=7;len++) {
  const count=6**len;
  for(let t=0;t<count;t++) {
    let a=[], idx=t;
    for(let w=0;w<len;w++) { a.push(BigInt(idx%6)); idx=Math.floor(idx/6); }
    for(const threshold of thresholds) {
      let bound=0;
      for(const c of a) if(c>0n) {
        let power=threshold, k=0;
        while(power<c){ power*=2n; k++; }
        bound+=k+1;
      }
      let tail=0n, unit=1n, hits=0;
      for(let n=len-1;n>=0;n--){
        tail+=a[n]*unit;
        unit*=2n;
        if(tail>=threshold*unit) hits++;
      }
      if(hits>bound) throw Error('weighted cover violated');
      checked++; exposed+=hits;
    }
  }
}
console.log('checked',checked,'covered positions',exposed);
