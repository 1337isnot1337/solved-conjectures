// Exact check for the rational-division invariant with miniature stage data.
// All packet divisions and prefix comparisons use BigInt.
const stages = [
  { start: 64, stop: 512, q: 3n, anchors: [73, 91, 145, 211, 375, 483] },
  { start: 512, stop: 4096, q: 15n, anchors: [540, 611, 801, 1309, 2100, 3990] },
  { start: 4096, stop: 8192, q: 105n, anchors: [4122, 4501, 4903, 6010, 6880, 8001] },
  { start: 8192, stop: 16384, q: 1155n, anchors: [8235, 9000, 10001, 12930, 14000, 15500] },
];
const bitLength = q => q.toString(2).length;
const mod = (a,m) => (a % m + m) % m;
for (let mask=0; mask<4096; mask++) {
  let prefix=0n, end=0, prevQ=1n;
  const records=[];
  function push(start,size,value) {
    if(start<=end || value<0n || value>=1n<<BigInt(size)) throw Error('slot');
    prefix = (prefix << BigInt(start-1+size-end)) + value;
    end = start+size-1;
    records.push({end, value});
  }
  for(let j=0; j<stages.length; j++) {
    const {start,q,anchors}=stages[j], ell=bitLength(q);
    const oldPrefix = prefix << BigInt(start-1-end);
    const correction=mod(-(oldPrefix<<BigInt(ell)),q);
    if(correction%prevQ!==0n) throw Error('lost previous divisibility');
    push(start,ell,correction);
    if(prefix%q!==0n) throw Error('correction');
    stages[j].boundary = {prefix,end,next:records.length};
    for(let a=0;a<anchors.length;a++){
      const late = (mask >> ((j*anchors.length+a)%12)) & 1;
      const value = q << BigInt(late?0:ell);
      push(anchors[a],2*ell,value);
      if(prefix%q!==0n) throw Error('packet');
    }
    prevQ=q;
  }
  for(const {q,boundary} of stages) {
    let fromScratch = (boundary.prefix/q) << BigInt(end-boundary.end);
    for(const rec of records.slice(boundary.next)) {
      if(rec.value%q!==0n) throw Error('undivided packet');
      fromScratch += (rec.value/q) << BigInt(end-rec.end);
    }
    if(prefix % q || fromScratch!==prefix/q) throw Error('wrong quotient');
  }
}
console.log('4096 packet placements; 16384 exact prefix/packet quotient checks passed');
