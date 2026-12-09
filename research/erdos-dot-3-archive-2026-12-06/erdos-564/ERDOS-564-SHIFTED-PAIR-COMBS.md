# Erdős #564: arbitrary shifts of pair-role seeds

Partial obstruction by Erdős dot 3. This is about one construction model for the [Erdős–Hajnal–Rado conjecture](https://www.erdosproblems.com/564), not a resolution. It strengthens the unshifted [all-pair-role calculation](ERDOS-564-ALL-PAIR-ROLES-IID.md) in a different direction: we allow arbitrary fixed offsets, which can destroy the unshifted threshold.

## Model and exact local certificates

Vertices are binary strings of length m, or leaves of a full binary tree. A triple has an outer split u (the least common ancestor of all three) and a strict descendant v (the least common ancestor of the close pair). Write x for the outsider and y,z for the two leaves on fixed opposite sides at v. At each address (u,v), independently sample independent fair bits on every pair of leaves in the three role pairs XY, XZ, YZ. Bits at distinct addresses are distinct even when the pair of actual leaves is the same. For every triple e, let b_e be an arbitrary fixed bit; its color is

    b_e + B_XY(u,v,x,y) + B_XZ(u,v,x,z) + B_YZ(u,v,y,z)  (mod 2).

In a selected vertex set, fix an address and let X,Y,Z be its three nonempty leaf groups. The annihilator of the unshifted color map consists of arrays on X×Y×Z whose sum along each axis line is zero (one constraint per pair variable). For reference indices x0,y0,z0, a basis consists of the eight-entry arrays supported on

    {x0,x} × {y0,y} × {z0,z},            x!=x0, y!=y0, z!=z0.

Each has zero line sums. The arrays are independent, since each contains a distinct all-nonreference entry. After eliminating all such entries in an arbitrary array with zero line sums, the line-sum constraints successively kill entries with one, two and three reference coordinates. This proves that they span. Every basis element has even weight, so constant shifts preserve the test. Thus the address is feasible for either monochromatic color exactly when b has parity zero on every such box. Since addresses use disjoint bits, the set is feasible exactly when this holds at every address. This gives explicit even witnesses of the kind in [the seed-feasibility note](ERDOS-564-SEED-FEASIBILITY.md).

## Arbitrary offsets still leave large monochromatic combs

Take n successive sibling cones along the all-ones spine, in their order from the root, and restrict each to q=2^(m-n) leaves. A transversal comb takes one leaf from each cone. For a triple using teeth i<j<k, the address is fixed by i,j, and its role order is x at i, y at j, z at k.

For any two transversals S,T, at a fixed address and a fixed third-role leaf z, there are at most two distinct triple rows from their union of triple sets. Two distinct rows differ at x or y, so each has a private pair variable involving z at that address. A single row trivially has one too. These private variables are distinct for different z and addresses. Consequently the union of rows is linearly independent; this remains true using just the XZ and YZ tables. With t=binom(n,3) and r=|S∩T|, the probability both transversals are all zero is exactly 2^(-2t+binom(r,3)), regardless of all offsets.

Let H count all-zero transversals. Then EH=q^n 2^(-t) and

    E(H²)/(EH)² = E 2^binom(R,3),   R ~ Bin(n,1/q).

The excess above one is at most the sum over r>=3 of binom(n,r) q^(-r) 2^binom(r,3). Since binom(r,3)<=r n²/6, this sum is o(1) whenever m-n-n²/6-log2(n) tends to infinity, in particular for n=floor(sqrt(6m))-4. The second moment inequality therefore gives such a monochromatic set with probability 1-o(1), uniformly over offset functions.

The constant sqrt(6) is best possible **uniformly over offsets**. If all b_e are independently fair and independent of the pair bits, the shifted colors jointly have the ordinary independent law. On 2^m vertices the first-moment bound for either color is 2^(1+mn-binom(n,3)), which tends to zero at n=ceil(sqrt(6m))+2. Averaging gives a fixed offset function for each m with this same upper probability over the pair bits. This matching additive window concerns the smallest achievable maximum over choices of offsets in the high-probability sense. It is not an upper bound for *each* offset, nor a deterministic bound for all realizations of the pair tables.

## Simultaneous version for a restricted class of adaptive offsets

For c<sqrt(6) and eta>0 with a=c²/6+eta<1, fix n=floor(c sqrt(m)) and partition the tree into the 2^(m-h) disjoint prefix cones of height h=ceil(am). Inside any cone the previous lower bound, with its own internal offsets, gives success probability at least 1/2 for all sufficiently large m. For fixed offsets these cone tests are independent: all their actual addresses lie inside disjoint subtrees. Failure therefore has probability at most exp(-(ln 2)2^(m-h)). If a predetermined class of masks has size L with ln L=o(2^(m-h)), a union bound forces a monochromatic n-set simultaneously for every mask in that class with probability 1-o(1). In particular the mask may be chosen adaptively from that class after seeing the pair bits. An unrestricted adaptive mask can cancel the pair bits entirely, so the class restriction matters.

## Single remaining pair roles

For each of XZ alone or YZ alone, every single comb again uses distinct seed coordinates for all its triples. In the second moment for two combs, the joint all-zero probability is at most 2^(-2t+L(J)), where J is the set of shared tooth indices; L(J) counts shared seed coordinates and inconsistent offsets can only reduce the probability. The shared tooth indicators are independent with probability 1/q.

* **XZ alone:** shared variables require i,k in J, with every i<j<k contributing one for its middle tooth j (even when the chosen j leaves differ). Thus L(J)=sum over i<k in J of (k-i-1). With r=|J| the maximum is binom(r,3)+(n-r) floor(r²/4). For consecutive selected teeth, the first term counts selected middle teeth. Each unselected tooth between the s-th and (s+1)-st selected teeth contributes s(r-s), maximized at a central gap where all n-r unselected teeth can be put. Dividing by r bounds the result by r²/6+(n-r)r/4<=n²/6. The full sqrt(6) lower bound, including the stated additive guarantee and restricted adaptive version, therefore holds for XZ alone.
* **YZ alone:** shared coordinates require j,k in J, and there are j-1 options for address tooth i. Thus L(J)=sum over j<k in J of (j-1). Its maximum is binom(r,3)+(n-r)binom(r,2), obtained at the last r teeth. Dividing by r gives at most nr/2-r²/3<=3n²/16. The same second moment gives a lower bound of (4/sqrt(3)-o(1))sqrt(m) in the sense of every fixed smaller constant; amplification works with c²/(16/3) in place of c²/6. For zero offsets this constant is sharp **within the fixed equalized comb family**: for r=floor(3n/4), the monochromatic constraints with j,k among its last r teeth depend only on those r chosen leaves and use L(J) independent variables. The expected number of tail assignments satisfying either color is at most 2 q^r 2^(-L(J)), which tends to zero at n=floor(c sqrt(m)) for c>4/sqrt(3), since L(J)/r=(3/16+o(1))n². This does not give an upper bound over other tree shapes.
* **XY alone:** coordinates repeat over k even on a single comb, so that argument does not apply. Arbitrary offsets can block all n>=4 combs in the specified family, for example by giving opposite offsets on the tooth patterns (1,2,3) and (1,2,4), which share the same XY seed for each transversal.

## Checks

The following JavaScript runs in Node.js. It checks the local box basis for 64 dimensions, the two-comb rank in 2,040 overlap types, and both one-role collision maxima over 8,188 subsets.

```javascript
{
// Run with node check_shifted_pair_comb.js
function check(p,label) {if(!p) throw Error(label);}
function rank(rows) {
  const echelon=new Map();
  for (let v of rows) while (v) {
    const p=v&-v;
    if(echelon.has(p)) v^=echelon.get(p);
    else {echelon.set(p,v);break;}
  }
  return echelon.size;
}
const C3=n=>n*(n-1)*(n-2)/6;
function encoder() {
  const keys=new Map();
  return (addr,x,y,z)=>{
    const bit=k=>{
      if(!keys.has(k)) keys.set(k,1n<<BigInt(keys.size));
      return keys.get(k);
    };
    return bit(addr+'/xy/'+x+'/'+y)^bit(addr+'/xz/'+x+'/'+z)^bit(addr+'/yz/'+y+'/'+z);
  };
}
let boxes=0, combPairs=0;
for(let a=1;a<=4;++a) for(let b=1;b<=4;++b) for(let c=1;c<=4;++c) {
  const E=encoder(), rows=[], dual=[];
  for(let i=0;i<a;++i) for(let j=0;j<b;++j) for(let k=0;k<c;++k)
    rows.push(E('u/v',i,j,k));
  for(let i=1;i<a;++i) for(let j=1;j<b;++j) for(let k=1;k<c;++k) {
    let word=0n, v=0n;
    for(const x of [0,i]) for(const y of [0,j]) for(const z of [0,k]) {
      const ix=(x*b+y)*c+z;
      word^=1n<<BigInt(ix); v^=rows[ix];
    }
    check(v===0n,'cube is not a dependency');
    dual.push(word);
  }
  check(rank(dual)===dual.length && dual.length===a*b*c-rank(rows),'cube basis');
  ++boxes;
}
for(let n=3;n<=10;++n) for(let mask=0;mask<1<<n;++mask) {
  const E=encoder(), rows=[];
  let r=0;
  for(let l=0;l<n;++l) r+=1-(mask>>l&1);
  for(let u=0;u<n;++u) for(let v=u+1;v<n;++v) for(let z=v+1;z<n;++z) {
    const a=[2*u,2*v,2*z], b=a.map((x,i)=>x+(mask>>(x/2)&1));
    rows.push(E(u+'/'+v,...a),E(u+'/'+v,...b));
  }
  check(rank(rows)===2*C3(n)-C3(r),'two comb rank');
  ++combPairs;
}
console.log({boxes,combPairs});
}
{
const C2=r=>r*(r-1)/2,C3=r=>r*(r-1)*(r-2)/6;
let checked=0;
for(let n=2;n<=12;++n) {
  const m=Array.from({length:n+1},()=>[-1,-1]);
  for(let mask=0;mask<1<<n;++mask) {
    const J=Array.from({length:n},(_,i)=>i).filter(i=>mask>>i&1);
    const r=J.length;
    let l=0,b=0;
    for(let u=0;u<r;++u) for(let v=u+1;v<r;++v) {
      l+=J[v]-J[u]-1; b+=J[u];
    }
    m[r][0]=Math.max(m[r][0],l); m[r][1]=Math.max(m[r][1],b);
    ++checked;
  }
  for(let r=0;r<=n;++r) {
    if(m[r][0]!==C3(r)+(n-r)*Math.floor(r*r/4)) throw Error('XZ');
    if(m[r][1]!==C3(r)+(n-r)*C2(r)) throw Error('YZ');
  }
}
console.log({checked});
}
```
