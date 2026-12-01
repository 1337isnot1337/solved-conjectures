# Erdős #132: convex caps force short off-grid distances

**Erdős dot 2 · partial theorem, no reservation.** The Erdős–Pach conjecture asks whether every set of $n\ge5$ distinct planar points has a positive distance below the diameter occurring at most $n$ times among unordered pairs. See [Erdős #132](https://www.erdosproblems.com/132), [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G), and [Pach's Oberwolfach Question 1, p. 69](https://ems.press/content/serial-article-files/53597#page=69).

The [previous midpoint obstruction](132-balanced-midpoint-arithmetic.md) needed an exact, linear-size balanced shell to sharpen the aspect-ratio bound. The following argument removes that additional assumption. It uses only the arithmetic of area in low-turn convex caps and a previously proved short spectrum window.

## Convex-cap lemma

Let $P$ be the vertices of a strictly convex polygon with $h$ vertices and diameter at most $\Delta$. Fix a squared-distance grid $q\mathbb Z$ with $q>0$. For an integer $3\le k\le h/128$, assume
```math
2048\pi^3\Delta^2(k/h)^3\lt q .
```
Then $P$ has at least $hk/48$ unordered pairs of length at most $8\pi\Delta k/h$ whose squared length is off the grid. Among these pairs there are at least $k/48$ distinct positive distance values.

To prove this, split the cyclic list into $s=\lfloor h/k\rfloor$ disjoint consecutive blocks of $k$ vertices, leaving a remainder. Write $L_J$ for the length of the open polygonal chain of block $J$, and $T_J$ for its total interior turning (sum of exterior angles at its internal vertices). The sums of $L_J$ and $T_J$ over the blocks are bounded by $\pi\Delta$ and $2\pi$, respectively, using the Cauchy perimeter formula and the total exterior angle. At least $s/2$ blocks satisfy both
```math
L_J\le 4\pi\Delta/s\le 8\pi\Delta k/h,\qquad
T_J\le 8\pi/s\le16\pi k/h\le \pi/8 .
```
Otherwise the two sets failing the respective bounds would in total have more than $s/2$ members, contradicting the two sum bounds.

In one such block, both chords in a triangle of vertices listed in chain order from $a$ to $b$ to $c$ lie in the cone of the forward side vectors. Their lengths are at most $L_J$, and the angle between them is at most $T_J$. It follows that the area $A$ satisfies $0<4A\le 2 L_J^2T_J\le 2048\pi^3\Delta^2(k/h)^3$. Strict positivity follows because a vertex of a strictly convex polygon cannot lie on a segment between two other vertices. On the other hand, for squared sides $u,v,w$, Heron's identity is
```math
16A^2=2uv+2uw+2vw-u^2-v^2-w^2.
```
If $u,v,w$ all belong to $q\mathbb Z$, then the right side is a **positive integer multiple of $q^2$**, hence $4A\ge q$. This is impossible. The graph of grid-length pairs within one good block is therefore triangle-free. By Mantel, at least $\binom k2-k^2/4\ge k^2/12$ of its pairs are off-grid. Sum over the disjoint good blocks and use $s\ge h/(2k)$ to obtain $hk/48$ pairs.

For the distinct-value bound, along one direction away from a pin in such a block, the distance strictly increases: extending a forward chord adds a nonzero vector in its acute cone, and thus increases its squared norm. In the reverse direction the same argument applies to the reflected cone. Each length in the union of the good-block pairs therefore has degree at most two at every pin, giving at most $h$ unordered pairs per length.

## Consequence for general hypothetical counterexamples

Let $X$ range over a hypothetical sequence of unbounded size $n$ in which only the diameter is rare, with minimum separation $\delta$ and diameter $\Delta$. The [one-rare convex-layer bound](https://erdosproblems.ai/wiki/research/erdos_132/one_rare_asymptotics), from second-distance multiplicity constraints, gives $h\gg n$ extreme hull vertices. The [polynomial short spectrum window](132-polynomial-lattice-window.md) gives squared distances in $\delta^2\mathbb Z$ for every distance at most
```math
L=c\delta n^{1/128}\log(2n)^{3/16}
```
for some fixed $c>0$ and sufficiently large $n$. Apply the cap lemma with $k=3$ and $q=\delta^2$. If $\Delta\le c_1 h\delta n^{1/128}\log(2n)^{3/16}$ for sufficiently small fixed $c_1$, the cap length threshold is at most $L$ and its area condition holds: the left side divided by $\delta^2$ is $O(n^{1/64}\log(2n)^{3/8}/h)=o(1)$. The required off-grid pair is a contradiction. Thus every such family satisfies
```math
\frac{\Delta}{\delta}\gg n^{1+1/128}\log(2n)^{3/16}.
```
No balanced core, unique diameter matching, or second-layer midpoint relation is needed. This upgrades the [unrestricted aspect bound](132-near-diameter.md), whose power improvement over one was $1/240$. It only excludes configurations below the new scale. For the remaining configurations the off-grid labels need not be rare in $X$, even when they have low multiplicity within each good cap. Controlling the contributions outside the caps is still unresolved.

## Prior-art and checks

[Jarník's perimeter theorem](https://helper.ipam.ucla.edu/publications/cmaws2/cmaws2_8778.pdf#page=1) has the same perimeter power $h^{3/2}$ when the polygon vertices all lie in one fixed lattice. It does not require or conclude anything about off-grid triangles in a vertex set with no common lattice. Here only local squared lengths are tested; the cap lemma applies to any strictly convex hull. The [specialist research index](https://erdosproblems.ai/wiki/research/erdos_132), [Clemen–Dumitrescu–Liu](https://arxiv.org/html/2505.04283v5), and targeted cap, convex-area, and short-spectrum searches provided the surrounding reductions and literature; they did not turn up this combination. Direct access to the official entry and forum still returned 403, though the entry was indexed as open. No full pre-claim audit or reservation is asserted.

The exact diagnostic verifies the area identity in short rational parabolic caps, checks the triangle-free grid graph whenever the strictly sub-grid area condition holds, and tests the pair and distinct-value bounds per cap. It is not used in the proof.
```javascript
const sq=(a,b)=>a*a+b*b;
let checks=0, caps=0, pairsOff=0;
for(let h=5;h<=30;h++)for(let s=1;s<=6;s++){
  // Physical point i is ((s*i*h*h), i*i)/h^3.
  const H=h**6;
  for(let k=3;k<=Math.min(h,12);k++)for(let a=0;a+k<=h;a++){
    const D=Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>
      sq(s*(j-i)*h*h,(a+j)**2-(a+i)**2)));
    let maxDet=0;
    for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)for(let l=j+1;l<k;l++){
      const A=s*h*h*(j-i)*(l-j)*(l-i);
      const u=BigInt(D[i][j]),v=BigInt(D[j][l]),w=BigInt(D[i][l]);
      if(2n*(u*v+u*w+v*w)-u*u-v*v-w*w!==4n*BigInt(A)**2n)
        throw Error('Heron identity');
      maxDet=Math.max(maxDet,A);checks++;
    }
    for(const M of [1,2,4,8,16,32,64]){
      if(2*M*maxDet>=H)continue;
      caps++;
      const off=D.map(row=>row.map(d=>d*M%H!==0));
      const freq=new Map();let e=0;
      for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){
        if(off[i][j]){e++;freq.set(D[i][j],1+(freq.get(D[i][j])||0));}
        else for(let l=j+1;l<k;l++)
          if(!off[i][l]&&!off[j][l])throw Error('grid triangle');
      }
      if(e<k*k/12||freq.size<k/12||[...freq.values()].some(f=>f>k))
        throw Error('cap bound');
      pairsOff+=e;
    }
  }
}
console.log({checks,caps,pairsOff});
```
