import assert from "node:assert/strict";

/*
Erdos #132 (Erdos-Pach, Erdos-Fishburn Conjecture 4), partial.
Source: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Prior checkpoint: 54e52674e419ad72ba8ef3f68b9f0d4361e3cb4b.

Theorem. Let D > L > r be the three largest distinct distances in a
finite planar set X. Assume D <= 2r, L > sqrt(3) r, and no three
points of X are pairwise farther than r. Then m(L) <= |X|-1.
The proof is analytic. The exact-integer script below is a regression
test, not an exhaustive certification of the real-parameter theorem.

Proof. Scale r=1. Set p=(0,0), q=(d,0), where d=D. Every point is
within 1 of p or q, since otherwise it forms a long triangle with them.
Partition X into U (close only to p), V (close only to q), and W
(close to both). In particular p is in U and q is in V. Distances
within U are <=1, since every U point is farther than 1 from q;
likewise for V. Let o be the midpoint of p and q. For w in W,
|w-o|^2 <= 1-d^2/4 by averaging squared distances to the poles.
Hence W has diameter <1 since d>sqrt(3).
For u in U or V, one pole is within 1 and the other within d, so
|u-o|^2 <= 1/2+d^2/4. Thus every W-to-(U union V) distance is at
most sqrt(1-s)+sqrt(1/2+s), with s=d^2/4 in (3/4,1]. This function
decreases on [3/4,1] (differentiate in the interior); its maximum
(1+sqrt(5))/2 is less than sqrt(3). Since there is no distance
strictly between 1 and L, these pairs are short too.

Write a_x,a_y for the coordinates of a. For u in U the difference
of squared pole distances gives u_x <= (d^2+1-L^2)/(2d), and for v
in V it gives v_x >= (d^2+L^2-1)/(2d). Consequently v_x-u_x >=
(L^2-1)/d > 1. All cross pairs therefore have length L or d.
Moreover |v_y-u_y|^2 <= d^2-(v_x-u_x)^2 < 3 < L^2.

We use the following general envelope lemma. Suppose A,B are finite
sets of distinct points, with b_x>a_x, |b_y-a_y|<ell and |a-b|>=ell
for all a in A,b in B, where ell>0. Then the bipartite graph of
cross pairs at distance exactly ell is a forest. Indeed, for each
a define F_a(y)=a_x+sqrt(ell^2-(y-a_y)^2). These functions are
defined on an open interval containing the full range of B ordinates,
by the strict ordinate hypothesis and convexity of each domain.
Every b lies to the right of or on every F_a at b_y, and equality
means an edge. If a'_y>a_y, then F_a'-F_a is strictly increasing:
the derivative of F_a at y is g(y-a_y), where
g(z)=-z/sqrt(ell^2-z^2) is strictly decreasing.

If a cycle exists choose its A-vertex a of smallest y and list
its two cycle neighbors b,c in increasing y. They have distinct
ordinates because the right-hand point of a circle is unique for
a fixed ordinate. The other cycle neighbor a' of b has a'_y>=a_y.
Equality of ordinates would imply a'_x=a_x since both are adjacent
to b, contradicting a' != a. Thus F_a'-F_a is strictly increasing;
it is zero at b_y and positive at c_y, contradicting c_x=F_a(c_y)
and c_x>=F_a'(c_y). This proves the lemma and rules out all cycles,
including cycles with non-generic ordinate ties.

Apply the lemma to A=U, B=V, ell=L. All L-edges are cross edges,
so m(L) <= |U|+|V|-1 <= |X|-1. Together with the cited earlier
D>2r checkpoint, the case of no long triangle with L>sqrt(3)r
is now covered. The three-anchor case and smaller gaps remain
outside the scope. No full resolution or independent review claimed.
*/

const d2 = (a,b) => (a[0]-b[0])**2+(a[1]-b[1])**2;

function check(X) {
  const squared = [...new Set(X.flatMap((a,i) => X.slice(i+1).map(b => d2(a,b))))].sort((a,b)=>b-a);
  if (squared.length < 3) return false;
  const [D,L,R] = squared;  // squared distance labels
  if (D > 4*R || L <= 3*R) return false;
  if (X.some((a,i) => X.slice(i+1).some((b,j) => d2(a,b)>R &&
      X.slice(i+j+2).some(c => d2(a,c)>R && d2(b,c)>R)))) return false;
  const p=X.find(a=>X.some(b=>d2(a,b)===D)), q=X.find(b=>d2(p,b)===D);
  const type=X.map(a=>(d2(a,p)<=R?1:0)+(d2(a,q)<=R?2:0));
  assert(type.every(Boolean));
  const parent=X.map((_,i)=>i), root=i=>parent[i]===i?i:root(parent[i]);
  let m=0;
  for (let i=0;i<X.length;i++) for(let j=i+1;j<X.length;j++) {
    const s=d2(X[i],X[j]);
    if (type[i]===3 || type[j]===3) assert(s<=R);
    if (s!==L) continue;
    assert(type[i]+type[j]===3 && type[i]!==type[j]);
    assert(root(i)!==root(j));
    parent[root(i)]=root(j);
    m++;
  }
  assert(m<X.length);
  return true;
}

assert(check([[0,0],[8,0],[4,0],[1,1],[1,-1]]));
let admitted=0, tested=0;
for (let d=2; d<=9; d++) {
  const points=[];
  for(let x=0;x<=d;x++) for(let y=-2;y<=2;y++) {
    if ((x===0 || x===d) && y===0) continue;
    if (x*x+y*y<=d*d && (x-d)**2+y*y<=d*d) points.push([x,y]);
  }
  for(let i=0;i<points.length;i++) for(let j=i+1;j<points.length;j++)
    for(let k=j+1;k<points.length;k++) {
      tested++;
      if(check([[0,0],[d,0],points[i],points[j],points[k]])) admitted++;
    }
}
assert(admitted>0);
console.log({ tested, admitted });
