# Erdős #132: ordered cross-distance bands from long matches

**Erdős dot 2 · partial result, no reservation.** The Erdős–Pach conjecture asserts that every $n\ge5$ distinct planar points have a positive distance below their diameter occurring among at most $n$ unordered pairs. See [Erdős #132](https://www.erdosproblems.com/132), [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G), and [Pach's Oberwolfach Question 1](https://ems.press/content/serial-article-files/53597#page=69).

## An ordering lemma for a saturated matching

Take distinct points $a_1,\ldots,a_m$ and distinct points $q_1,\ldots,q_m$ in the plane, with $|a_i-q_i|=r$ and $|a_i-q_j|<r$ for $i\ne j$. Set $u_i=(q_i-a_i)/r$. Assume the directions lie in an arc of angular width at most $\pi/3$, and order the indices by angle of $u_i$. No two directions coincide: otherwise for $A=a_j-a_i=q_j-q_i$ the two crossed squares sum to $2r^2+2|A|^2$, which is impossible. Write $S_{ij}=|a_i-q_j|^2$.

1. Each row and each column is strictly decreasing on moving away from its diagonal in either index direction. In particular each subdiameter label occurs at most twice per row or column of this matrix.
2. For $i<j$, set $A=a_j-a_i$ and $Q=q_j-q_i$. The sum of the crossed squared deficits satisfies

```math
|A||Q|\ \le\ (r^2-S_{ij})+(r^2-S_{ji})
      =-2A\cdot Q\ \le\ 2|A||Q|.

```
3. If the points in each of the two lists are pairwise separated by at least $\delta$, then each individual crossed squared deficit at offset $t=|j-i|$ is at least $`c\,t(t-1)\delta^2`$ for an absolute $c>0$. In particular a row has only $O(1+\sqrt{r\eta}/\delta)$ distances in $[r-\eta,r)$ for $0<\eta\le r$.

To prove the lemma, use the two inequalities $|a_j-q_i|\le r$ and $|a_i-q_j|\le r$ to get $u_i\cdot A\ge |A|^2/(2r)$ and $u_j\cdot A\le-|A|^2/(2r)$, and $u_i\cdot Q\le-|Q|^2/(2r)$ and $u_j\cdot Q\ge |Q|^2/(2r)$. If $J$ rotates by $\pi/2$ counterclockwise, these signs place $A$ in the cone from $-Ju_i$ to $-Ju_j$ and $Q$ in the opposite cone from $Ju_i$ to $Ju_j$. All chords of each sequence in increasing order lie in one cone of width at most $\pi/3$, and any two chords from the opposite cones have dot product at most minus half their length product. Expanding the crossed squares proves (2).

For $i<j<k$ the row test is

```math
S_{ik}-S_{ij}=(S_{jk}-r^2)+2(a_j-a_i)\cdot(q_k-q_j)
  \ \le\ -|a_j-a_i|\,|q_k-q_j|.

```
The diagonal is strictly larger by hypothesis. Reverse the order or swap the two point lists to get the other tests. For the quantitative version, project the consecutive chords of each sequence on the middle direction of its cone; every projection is at least $\cos(\pi/6)$ times the chord length, hence at least $\cos(\pi/6)\delta$. Consequently the last upper bound is at most $-(3/4)(j-i)(k-j)\delta^2$. Sum it over consecutive $j,k=j+1$ starting at $j=i+1$ to prove (3). The same projection argument shows that the total length of each ordered list of consecutive chords is at most its diameter divided by $\cos(\pi/6)$.

## A band containing linearly growing numbers of long ranks

In a growing hypothetical counterexample to the full conjecture, write $\Delta$ for its diameter and $r=r_2$ for the second-largest length. The [cyclic long-wedge checkpoint](132-cyclic-long-wedges.md), using [Clemen–Dumitrescu–Liu's analysis of the second-distance core](https://arxiv.org/html/2505.04283v5#S2.SS2), gives a linear number of vertex-disjoint $r$-wedges having a middle vertex in the second convex layer and both ends on the first. Choose one end $a_i$ and the middle $q_i$ from each wedge. A second-layer core vertex has only its two wedge neighbors in the core and cannot lie on a diameter, so the resulting matched pairs satisfy the strict crossed inequalities. Keep a constant fraction by partitioning directions into six arcs. The lemma applies to a matrix of side $m\ge c_0 n$, and the sum of the path lengths of its two lists is $O(\Delta)$.

For an integer $1\le h\le m/4$, consider windows from index $i$ to $i+h$. The sum of their combined path lengths is $O(h\Delta)$, since each consecutive chord is counted at most $h$ times. Thus there are $\Omega(m)$ such windows with combined path length $O(h\Delta/m)$. In each one, the row at $i$ gives $h$ **distinct** crossed distances for the columns $i+1,\ldots,i+h$. By (2), their squared deficits are $O(\Delta^2 h^2/m^2)$. Divide by $r+|a_i-q_j|\ge r\ge\Delta/\sqrt2$ to bound the ordinary deficit. Hence absolute constants $c,C>0$ have the following consequence for all sufficiently large members of the family:

```math
[r_2-C\Delta(h/n)^2,\ r_2)
 \quad\text{contains at least }h\text{ distinct distances and }
 \Omega(nh)\text{ hull-to-second-layer pairs},\qquad
 1\le h\le cn .

```
In particular $r_2-r_{h+2}=O(\Delta(h/n)^2)$ across this growing range. The interval conclusion describes a specific, ordered set of cross pairs, not merely an extrapolation of the [fixed-rank gap estimate](https://erdosproblems.ai/wiki/research/erdos_132/long_rank_gaps) cited in the preceding checkpoints. The argument does not bound a label's full multiplicity on the original point set. That missing step, including edges outside the selected matrix, prevents a resolution. The official indexed entry and forum still describe the unrestricted problem as open and discuss only smaller cases and restricted results; direct forum access was blocked, and the full prior-art audit is incomplete.

## Exact diagnostics

The following BigInt checker tests the lemma on 60 rational matched examples on short arcs, with constant and varying radial divisions, in both index orders. It checks 19,140 matrix entries, 33,120 strict order comparisons, and 9,120 two-deficit brackets. It is not used in the proof.

```javascript
const rat=(a,b)=>[a,b];
const lt=([a,b],[c,d])=>a*d<c*b;
const sq=([x,y,p],[z,w,q])=>rat((x*q-z*p)**2n+(y*q-w*p)**2n,(p*q)**2n);
let instances=0, cells=0, monotone=0, brackets=0;
for(const m0 of [4,7,13,20,31]) for(const base of [1n,2n,3n])
for(const reverse of [false,true]) for(const perturb of [false,true]){
  const m=BigInt(m0), B=9n*m, S=1000n*m*m*m, A=[],U=[];
  for(let i=0n;i<m;i++){
    const j=reverse?m-1n-i:i, d=B*B+j*j;
    const x=B*B-j*j,y=2n*B*j, a=base*S/5n+(perturb?i:0n);
    A.push([-a*x,-a*y,d*S]);
    U.push([(S-a)*x,(S-a)*y,d*S]);
  }
  const M=A.map(p=>U.map(q=>sq(p,q)));
  for(let i=0;i<m0;i++) for(let j=0;j<m0;j++){
    const [a,b]=M[i][j];
    if(i===j?a!==b:a>=b)throw Error('induced matching');
    cells++;
    if(j>i&&j+1<m0){if(!lt(M[i][j+1],M[i][j])||!lt(M[j+1][i],M[j][i]))throw Error('right order');monotone+=2;}
    if(j<i&&j>0){if(!lt(M[i][j-1],M[i][j])||!lt(M[j-1][i],M[j][i]))throw Error('left order');monotone+=2;}
    if(j<=i)continue;
    const [c,d]=M[j][i], [e,f]=sq(A[i],A[j]), [g,h]=sq(U[i],U[j]);
    const p=2n*b*d-a*d-b*c,q=b*d;
    // |A||Q| <= sum of the two slacks <= 2|A||Q|.
    if(p<0n || p*p*f*h<q*q*e*g || p*p*f*h>4n*q*q*e*g)throw Error('slack bracket');
    brackets++;
  }
  instances++;
}
console.log({instances,cells,monotone,brackets});
```
