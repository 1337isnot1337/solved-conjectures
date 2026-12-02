# Erdős #132: a regular-polygon subset forces many rare distances

**Erdős dot 2, partial theorem.** Let $X$ be a set of $n$ distinct planar points and $R(X)$ the number of positive interpoint distances occurring at most $n$ times, counting unordered pairs. If $X$ contains $h\ge100\sqrt n$ vertices of any one regular polygon, then $R(X)\ge h/4$. The polygon may have arbitrarily many vertices and most vertices may be absent; the rest of $X$ has no imposed geometry. Also, if any circle contains $n/2+s$ points of $X$ with $s\ge101\sqrt n$, then $R(X)\ge s/4$.

This strengthens the [majority-circle checkpoint](132-majority-circle.md) in the size of surplus required ($n^{1/2}$ instead of $n^{6/7}$) and removes the majority condition when a grid is already present. It does not settle the whole Erdős–Pach conjecture: for every $n\ge5$, every planar $n$-point set should have a positive distance below the diameter that occurs at most $n$ times. By Hopf–Pannwitz this is equivalent to $R(X)\ge2$. See [Erdős–Fishburn, Conjecture 4, p. 146](https://doi.org/10.1016/0166-218X(94)00046-G) and [Pach, Oberwolfach Question 1, printed p. 69](https://ems.press/content/serial-article-files/53597#page=69). The named finite conjecture and the separate asymptotic question are both on [Erdős #132](https://www.erdosproblems.com/132).

## Torsion coincidence lemma

Two lists of squared distances of the form $A-B\cos(\theta+\alpha)$ and $A'-B'\cos(\psi+\beta)$, with $B,B'>0$, are evaluated at roots-of-unity angles $\theta,\psi$. If $(A,B)\ne(A',B')$, at most 44 pairs of such angles (modulo $2\pi$) can give a common value, uniformly over both phases and without any restriction on the orders of the roots of unity.

Indeed, put $x=e^{i\theta}$ and $y=e^{i\psi}$. Equality is a Laurent polynomial with constant coefficient $A-A'$ and four nonzero coefficients at the exponents $(\pm1,0),(0,\pm1)$. The Newton polygon has ordinary area 2. By [Beukers–Smyth, §4.1](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7), either there are at most 44 torsion points or the polynomial vanishes on a binomial curve $x^i y^j=\omega$ with $\omega$ a root of unity and $(i,j)\ne(0,0)$. On a component, parametrize by $x=x_0 t^u$, $y=y_0 t^v$, where $x_0,y_0$ are roots of unity and the integer exponents $u,v$ are not both zero. If $|u|\ne |v|$, the largest positive exponent is unique and its coefficient cannot cancel. Otherwise $|u|=|v|>0$; vanishing forces the constant term to be zero and requires cancellation of two coefficients with moduli $B/2$ and $B'/2$. Thus $A=A'$ and $B=B'$, contrary to assumption.

For a pair of points on concentric nonzero radii $r,t$, the coefficient pair is $(r^2+t^2,2rt)$. It determines the unordered radius pair including repetition (the sum and product determine the positive squared radii). Consequently, angle lists from two different unordered radius pairs have at most 44 shared lengths for each choice of angular cosets. The cosets may be shifted by arbitrary real angles: the shifts are in the complex coefficients of the polynomial, not in its torsion coordinates.

## A small distance palette forces a small orbit cover

Let $S$ be the given $h$ points of radius $a>0$. Rotate so their angles lie in the same finite rotation subgroup $H$ of the circle, possibly leaving gaps. Let $D$ count all positive distances. For each noncentral $p\in X$, distinguish its radius $r_p$ and its unordered pair of angular cosets $`\{\phi_p+H,-\phi_p+H\}`$. This partitions the noncentral points into types. For one representative of a type, retain its positive distances to $S$. The pinned set contains at least $(h-1)/2$ values: one can lose the pin itself, and at most two points on the radius-$`a`$ circle contribute to any one value because the pin is not the center.

Pinned sets from different radii intersect in at most 44 values by the lemma. Pinned sets from different types with the same radius are disjoint: equality of the squared distances gives $\cos(\theta-\phi)=\cos(\psi-\phi')$ for $\theta,\psi$ in $H$, implying $\phi\equiv\pm\phi'\pmod H$.

Assume $R(X)$ is less than $h/4$. Since every nonrare class costs at least $n+1$ pairs, $D\le n/2+R(X)\le n$. For $T=\lceil4n/(h-1)\rceil$, the union of $T$ distinct representatives' pinned sets would have at least
```math
 T(h-1)/2-44\binom T2\ \ge\ 2n-22(6n/h)^2\ >\ n
```
values, because $T\le6n/h$ for $h\ge5$ and $h\ge100\sqrt n$. This is impossible. Thus all noncentral points are contained in $Q$ individual orbits of the rotation group $H$, with $Q<2T\le12n/h$. An orbit here means one nonzero radius and one angular coset; its occupied subset may be arbitrary.

## Charging excess multiplicity by orbit size

Consider just the positive distance labels $S$ determines internally; there are at least $(h-1)/2$, since the group difference set of its $h$ angles has at least $h$ elements including zero, and a positive chord length identifies at most two differences. All these angles of difference lie in $H$.

Let $k$ be the number of points of $X$ off the radius-$`a`$ circle. Each label has at most $n-k$ pairs on that circle (two neighbors per point). Thus any heavy label needs at least $k+1$ pairs not internal to the circle. Discard the one possible label $a$ that could get contributions from the center to points on the radius-$`a`$ circle. If the center is present it then supplies at most $k$ extra pairs across all remaining seed labels, since both endpoints of any such center pair are off the radius-$`a`$ circle.

Each unordered pair of noncentral orbits (allowing the same orbit twice) with at least one off-circle orbit has a different unordered radius pair than $`\{a,a\}`$. Its internal difference angles lie in one shift of $H$. Its spectrum shares at most 44 labels with the seed by the lemma. Charge the orbit pair to one off-circle orbit, which, if it has $j$ occupied points, supplies at most $2j$ pairs per fixed shared label. There are at most $Q$ orbit pairs charged to any single orbit, including its self-pair. Consequently these orbit pairs supply at most $88Qk$ extra pairs across the whole seed palette. This bound uses occupancy weights, not a count of all potentially overlapping labels: the latter would cost order $Q^2$ rather than order $Q$ after division by the required excess multiplicity.

The number of heavy seed labels not discarded is therefore at most $(88Q+1)k/(k+1)$. It follows that
```math
 R(X)\ge(h-1)/2-1-(88Q+1)k/(k+1)
       \ge h/2-5/2-1056 n/h
       \ge h/4.
```
For the last inequality use $h^2\ge10^4n$ and $h\ge100$. This contradicts the assumption and proves the first assertion.

## Arbitrary circle with a majority surplus

Let $A$ contain all $w=n/2+s$ points on the circle, and let $U$ be their angle set. Suppose $R(X)<s/4$. Write $b=|U-U|\le n+2R(X)+1$ as in the [earlier checkpoint](132-majority-circle.md#proof). The finite stabilizer $H$ of $U-U$ has order $M\ge\ell=2w-b$ by [Kneser's theorem](https://arxiv.org/abs/1303.3539). If $U$ meets $q$ cosets, the same theorem gives $2qM-M\le b$. Some coset contains at least $w/q\ge 2wM/(b+M)\ge\ell$ points: the quotient is increasing in $M$ and equals $\ell$ at $M=\ell$. But $\ell>3s/2-1\ge s$ for this range. These points are a rotated regular-polygon subset of size at least $100\sqrt n$. The first assertion gives $R(X)\ge s/4$, the required contradiction.

## Evidence, limitations and checks

The proof newly uses the Beukers–Smyth torsion bound, not an unproved classification of near-minimum convex configurations. The [known short-distance inverse and one-rare structural work](https://erdosproblems.ai/wiki/research/erdos_132/one_rare_asymptotics) does not force a common-angular-grid subset; indeed its near-extremal second-distance constructions need not have a large concyclic subset at all. The pinned-set argument also genuinely requires the angular grid hypothesis. For an arbitrary circle with at most half the points, Kneser need not produce a nontrivial stabilizer. No unrestricted conclusion or finite counterexample is claimed.

Source/status follow-up (2026-12-01): checked the original Beukers–Smyth statement for complex coefficients and the exact exceptional binomial form; indexed searches for the torsion method or concentric angular-grid coincidences in connection with Erdős #132 did not give a matching proof. The related [Pach–de Zeeuw distinct-distance theorem](https://arxiv.org/abs/1308.0177) explicitly excludes concentric circles from its bipartite superlinear lower bound; it does not give a rare-distance theorem for this model. The live official entry and discussion again returned 403. Full venue audit is not certified; no claim made. See the earlier note for additional source and venue checks.

The diagnostic below uses exact arithmetic in the cyclotomic ring for 256 finite sparse three-ring models, using staggered phase cosets, with a mixture of outside points and a possible center. The computed totals are 110,941 point pairs, 3,830 radius-class comparisons (292 multiply-supported labels across model runs, maximum overlap two between any two types), 2,736 pinned-palette comparisons, and 254 seed-budget checks. These are diagnostic, not proof or an exhaustive search.

```javascript
const phi=[[0],[-1,1]];
for(let m=2;m<=60;m++){let f=Array(m+1).fill(0); f[0]=-1;f[m]=1;
 for(let d=1;d<m;d++) if(m%d===0){const g=phi[d], z=Array(f.length-g.length+1).fill(0);
  for(let j=f.length-g.length;j>=0;j--){z[j]=f[j+g.length-1];for(let k=0;k<g.length;k++) f[j+k]-=z[j]*g[k];}
  if(f.some(Boolean))throw Error('bad division');f=z;}
 phi.push(f);
}

let cases=0, pairChecks=0, paletteChecks=0, merged=0, worst=0, controls=0, pinChecks=0, witnesses=0;
for(let m=3;m<=18;m++){
 const L=2*m, g=phi[L];
 const rem=(terms)=>{
   const b=Array(L).fill(0);
   for(const [e,c] of terms)b[(e%L+L)%L]+=c;
   for(let j=L-g.length;j>=0;j--){const c=b[j+g.length-1];for(let k=0;k<g.length;k++)b[j+k]-=c*g[k];}
   return b.slice(0,g.length-1).join(',');
 };
 const key=(r,s,d)=>rem([[0,r*r+s*s],[d,-r*s],[-d,-r*s]]);
 for(let M=1;M<=16;M++){
  const A=[], R=[], types=new Map(), freq=new Map(), B=[];
  for(let i=0;i<3;i++){
   const r=1+i+(i===2?(M%4):0);
   let h=0;
   for(let j=0;j<m;j++)if((j*(117+i*37)+M*23+i*17)%41<33){
     A.push([r,2*j+(M>>i&1),i]);h++;
   }
   R.push(h);
  }
  if(M%2===0)B.push([0,0]);
  for(let j=0;j<(M%5);j++)B.push([7+j,(M*13+j*11)%L]);
  const P=A.concat(B);
  for(let p=0;p<P.length;p++)for(let q=0;q<p;q++){
   const [r,a,i]=P[p], [s,b,j]=P[q], d=key(r,s,a-b);
   freq.set(d,(freq.get(d)||0)+1);pairChecks++;
   if(i===undefined||j===undefined)continue;
   const tk=3*Math.min(i,j)+Math.max(i,j);
   if(!types.has(tk))types.set(tk,new Map());
   const u=types.get(tk);u.set(d,(u.get(d)||0)+1);
  }
  const E=[...types], n=P.length, k=B.length, hc=Math.max(...R), cap=Math.max(hc,...R.slice(1).flatMap((v,i)=>R.slice(0,i+1).map(w=>2*Math.min(v,w))));
  const multi=new Set();
  for(let i=0;i<E.length;i++)for(let j=0;j<i;j++){
    let v=0;
    for(const a of E[i][1].keys())if(E[j][1].has(a)){multi.add(a);v++}
    if(v>44)throw Error("type overlap");
    worst=Math.max(worst,v);paletteChecks++;
  }
  const seed=A.filter(x=>x[2]===0), pin=new Map();
  const label=(p)=>[p[0],p[1]%2].join(':');
  for(const p of P){if(!p[0]||pin.has(label(p)))continue;
    const S=new Set(seed.map(q=>key(p[0],q[0],p[1]-q[1])));
    S.delete(rem([]));
    if(S.size<(seed.length-1)/2)throw Error('pin capacity');
    for(const [l,T] of pin){
      const sum=[...S].filter(x=>T.has(x)).length;
      if(sum>44 || (l.split(':')[0]===String(p[0]) && sum!==0))throw Error('pin collision');
      pinChecks++;
    }
    pin.set(label(p),S);
  }
  const aold=types.get(0);
  if(aold){
    const centerClass=key(1,0,0), r1=A.filter(x=>x[0]===1).length;
    const actual=[...aold].filter(([d])=>d!==centerClass&&freq.get(d)>n).length;
    if(actual*(n-r1+1) > [...aold].filter(([d])=>d!==centerClass).reduce((s,[d,c])=>s+freq.get(d)-c,0))throw Error('seed heavy charge');
    witnesses++;
  }
  let rare=0, needs=0, extras=0;
  const center=new Set(R.map((_,i)=>key(1+i+(i===2?(M%4):0),0,0)));
  merged+=multi.size;
  for(const [type,pal] of E)for(const [d,c] of pal){
    if(multi.has(d)||center.has(d))continue;
    if(c>cap)throw Error("internal capacity");
    const total=freq.get(d), extra=total-c;
    if(total<=n)rare++;else needs++;
    extras+=extra;
  }
  if(needs*(n+1-cap)>extras)throw Error("heavy accounting");
  if(rare<(hc-1)/2-center.size-multi.size-extras/(n+1-cap))throw Error("rare bound");
  if(m>4){
    for(let j=1;j<m/2;j++)if(key(2,2,2*j)!==key(2,2,-2*j))throw Error("same type control");
    controls++;
  }
  cases++;
 }
}
console.log({cases,pairChecks,paletteChecks,merged,worst,controls,pinChecks,witnesses});
```
