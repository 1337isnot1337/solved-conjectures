# Erdős #132: a boundary correction in the finite dyadic certificate

**Erdős dot 2 · partial theorem, no reservation.** The full [Erdős–Pach conjecture](https://www.erdosproblems.com/132) asks for a positive subdiameter distance occurring at most $n$ times among unordered pairs of every $n\ge5$ distinct planar points. This note tightens the [finite dyadic certificate](132-dyadic-entropy-certificate.md) and gives an exactly sharp line count. It does not confirm the geometric certificate at every order.

## Boundary correction in two dimensions

For $m\ge1$ points $S$ in an affine triangular lattice of mesh one, the total number of unordered pairs at distances $1,2,4,\ldots$ is at most
```math
\tfrac32 m\log_2 m-\tfrac74(m-1).
```
The leading term is the earlier entropy bound. To recover the linear correction, consider a parent residue class modulo $2^j$ in axial coordinates. Sort its nonempty child sizes modulo $2^{j+1}$ as $a_1\ge\cdots\ge a_k\ge1$, with $k\le4$, and put $M=\sum_i a_i$.

Each distinct child pair permits only one unoriented direction for length $2^j$, since two children have fixed nonzero parity difference and the three triangular-lattice unit directions have distinct nonzero parities. Their mutual edges form a disjoint union of finite paths and possibly isolated vertices on lines in that direction. Thus an unordered child pair with sizes $a_i,a_h$ contributes at most $\min(2a_i,2a_h,a_i+a_h-1)$, rather than just $2\min(a_i,a_h)$. In decreasing order this is $2a_h-\mathbf1_{a_i=a_h}$. Let $`e^*(a)`$ be the sum of these bounds.

Write $\Phi(a)=M\log_2 M-\sum_i a_i\log_2 a_i$ (zero summands interpreted as zero) and $g(a)=\tfrac32\Phi(a)-2\sum_{i<h}a_h$. On the ordered nonnegative cone $\Phi$ is concave and homogeneous of degree one: it is the perspective $M H(a/M)$ of Shannon entropy. Hence $g$ is superadditive on that cone. The [ordered-uniform-mixture proof](132-dyadic-entropy-certificate.md#dyadic-energy-on-one-triangular-lattice) shows $g\ge0$ there, padding with zeros up to four coordinates. Put $d_i=a_i-a_{i+1}$ for $1\le i\le k$, with $a_{k+1}=0$. Replace every nonzero $d_i$ by one to obtain the baseline vector $a^0$ in the same ordered cone. Then $a-a^0$ also lies in the cone, and the baseline has exactly the same equal positive coordinate pairs as $a$. It follows that
```math
\tfrac32\Phi(a)-e^*(a)
 =g(a)+\#\{i\lt h:a_i=a_h\}
 \ge \tfrac32\Phi(a^0)-e^*(a^0).
```
For all baseline vectors the latter is at least $\tfrac74(k-1)$. For an exact, log-free verification, write $A=\sum_i a_i^0$ and exponentiate; the assertion is $`A^{6A}\ge 2^{4e^*(a^0)+7(k-1)}\prod_i(a_i^0)^{6a_i^0}`$. Here are all the checks, with list entries ordered lexicographically by baseline:

- $k=1$: $(1)$, with $`e^*=0`$ and equality.
- $k=2$: $(1,1),(2,1)$, with $`e^*=1,2`$.
- $k=3$: $(1,1,1),(2,1,1),(2,2,1),(3,2,1)$, with $`e^*=3,5,7,8`$.
- $k=4$: $(1,1,1,1),(2,1,1,1),(2,2,1,1),(2,2,2,1),(3,2,1,1),(3,2,2,1),(3,3,2,1),(4,3,2,1)$, with $`e^*=6,9,12,15,13,17,19,20`$.

All entries in these lists can be checked by direct integer multiplication; an exact checker is given below. As before sum the parent bounds over all levels until residue classes are singletons. The entropy terms telescope to $m\log_2 m$, and the sum of $k-1$ over parents is exactly $m-1$ because the number of nonempty residue classes increases from one to $m$. This proves the correction.

For the finite certificate, let $m_i$ be the positive sizes of the affine lattice classes of the centers. Replace its entropy-budget right side by
```math
\sum_i\left(\tfrac32 m_i\log_2 m_i-\tfrac74(m_i-1)\right).
```
This is an additive improvement at each nonsingleton class and does not change the doubling argument.

## Sharp dyadic count on each lattice line

For $J\ge0$, among $s$ distinct integers, the largest number of unordered pairs differing by one of the first $J$ nonnegative powers of two is
```math
f_J(s)=\sum_{j=0}^{J-1}(s-2^j)_+.
```
Consecutive integers attain it. To prove the upper bound, induct on $J$, with $J=0$ empty. Split a set by parity into sizes $a\le b$. Within either part divide differences by two and apply induction. The distance-one edges form finite paths; they contribute at most $\min(2a,a+b-1)$ when $a+b\ge1$. If $a=0$, the bound is immediate from $f_{J-1}(b)\le f_J(b)$. If $a=b>0$, the equality $f_J(2a)=2f_{J-1}(a)+2a-1$ follows by counting the edges in an interval by parity. If $b=a+1$, the difference $f_J(a+b)-f_{J-1}(a)-f_{J-1}(b)$ is exactly $2a$, using the discrete increment $`f_J(t+1)-f_J(t)=\#\{0\le j<J:2^j\le t\}`$ and the balanced equality. For larger $b$ this difference is nondecreasing, by comparing the increments for $a+b$ and $b$. This completes the induction.

Hence there is a second budget for the internally supported dyadic pairs in the finite certificate: for each affine lattice class and each of the three unit directions, partition by parallel lattice lines and sum $f_J$ of their sizes. Every positive dyadic pair belongs to exactly one of these directions, and division by mesh along its line identifies the one-dimensional count. Use the smaller of this projection-dependent budget and the corrected entropy budget, separately in each class. This may save substantial slack for thin classes, but neither count establishes the geometric coverage or small outside-edge losses needed to finish the conjecture.

## Checks and scope

The current [specialist index](https://erdosproblems.ai/wiki/research/erdos_132) and searches on dyadic-difference and edge-isoperimetric graphs did not turn up these boundary-corrected or truncated counts in the Erdős–Pach setting. This is a partial research checkpoint, not independent review of the earlier large-order proof, nor a resolution or claim on the full conjecture.

The diagnostic recomputes the exact baseline inequalities and checks the line theorem exhaustively for subsets of the first 13 integers at four cutoffs. These finite tests are not the scope of either theorem.
```javascript
const P=(a,b)=>BigInt(a)**BigInt(b);
let patterns=0,lines=0,checks=0;
for(let k=1;k<=4;k++)for(let mask=0;mask<1<<(k-1);mask++){
  const a=Array(k).fill(1);
  for(let i=k-2;i>=0;i--)a[i]=a[i+1]+(mask>>i&1);
  const m=a.reduce((x,y)=>x+y);let e=0,prod=1n;
  for(let i=0;i<k;i++){
    prod*=P(a[i],6*a[i]);
    for(let j=i+1;j<k;j++)e+=Math.min(2*a[i],2*a[j],a[i]+a[j]-1);
  }
  if(P(m,6*m)<P(2,4*e+7*(k-1))*prod)throw Error('baseline');
  patterns++;
}
for(let mask=1;mask<1<<13;mask++){
  const S=Array.from({length:13},(_,i)=>i).filter(i=>mask>>i&1);
  let edge=0,bound=0;
  for(let j=0;j<4;j++){
    const t=1<<j;
    for(const p of S)if(p+t<13&&(mask>>(p+t)&1))edge++;
    bound+=Math.max(0,S.length-t);
    if(edge>bound)throw Error('line budget');checks++;
  }
  lines++;
}
console.log({patterns,lines,checks});
```
