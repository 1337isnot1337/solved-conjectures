import assert from "node:assert/strict";
/*
Erdos #132 (Erdos–Pach, Erdos–Fishburn Conjecture 4), partial.
Primary: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Earlier wide-gap three-anchor count: 8cc9bb58638fb38626267f3c10a9b53c28bd373a.

Theorem. If D>L>r are the top three distances with L>sqrt(3)r,
and the largest subset with pairwise distances >r has size at
most three, then the graph G of pairs at distance <=r is
chordal or is precisely an induced seven-cycle on all seven
points. In the latter case m(r)<=7. In particular, a wide-gap
counterexample in the three-anchor regime must have chordal G.
This is not a proof of the remaining chordal case.

Scale r=1. G has no claw: two among any three rays from a center
make angle <=120 degrees, and their endpoints within 1 of the
center are then within sqrt(3) of each other. Because there is
no distance in (1,sqrt(3)], at least two leaves would be adjacent.
G has no independent set of four by hypothesis.

For an induced k-cycle x_i, k=4,5,6, set z_i=x_{i+1}-x_i.
Then sum z_i=0 and sum |z_i|^2<=k. Diagonalizing the cyclic shift
by the discrete Fourier basis in each coordinate, the squared
norm of (I+shift) on the zero-mean subspace is
max_{1<=j<k}|1+exp(2pi*i*j/k)|^2=4 cos^2(pi/k)<=3.
Hence sum |x_{i+2}-x_i|^2<=3k, whereas every such chord is
long and has squared length >3, a contradiction. A cycle of
length >=8 contains an independent set of four. Only holes of
length seven remain.

Combinatorial extension lemma. An induced C7 in a claw-free
graph of independence number <=3 with no induced C4,C5,C6
extends only to a blow-up by cliques. For the one-vertex step,
label the cycle 0..6, and record the outside vertex's cycle
neighbors as a seven-bit mask. The exact check below enumerates
all 128 masks, rejecting a mask if the eight-vertex graph has
a claw, independent four-set, or induced C4,C5,C6. The surviving
masks are exactly the seven consecutive triples. Assign the
outside vertex the type of its triple's middle vertex, and
the original cycle vertices their own types. Replacing original
vertex i by any outside vertex x of its type leaves an induced
C7. For any second outside vertex y the other six adjacencies
on that replacement cycle determine the full mask: distinct
triple masks have Hamming distance >=2. It follows that any two
distinct vertices of the same type are adjacent, and vertices
of distinct types are adjacent exactly when their types are
consecutive on C7.

Geometric common-neighborhood lemma (no alpha bound required).
For any two distinct points p,q with |p-q|=s<=1, their common
long neighbors induce no P4 in G. Put p,q at (-s/2,0),(s/2,0).
A common long neighbor has labels (L,L),(D,D),(L,D) or (D,L).
The equal-label assignments are on the vertical axis at
heights +/-sqrt(R^2-s^2/4), with magnitude >sqrt(11)/2>1.
If the mixed assignments occur, they have abscissae +/-m
for m=(D^2-L^2)/(2s)>0, and the same possible heights +/-b
for b>=0. If b<=1/2 then (m-s/2)^2+b^2=L^2 implies
m>s/2+sqrt(11)/2>1: the negative root is impossible since
m-s/2>=-1/2. Both mixed columns are consequently separated
by horizontal distance >1 from the axis and each other.
Each column has <=2 vertices and each axis half has <=2;
the two axis halves are separated by >1. No P4 is possible.
If there are no mixed intersections, the same argument applies
to the axis alone. If b>1/2, opposite half-planes have no
short edges, since mixed heights differ across the axis by
2b>1 and equal-label heights have magnitude >1. Each half
has at most four candidates, exactly one per assignment.
An induced P4 there would require all four. The two mixed
points have identical neighborhoods among the other two,
by reflection in the axis, and no two vertices of a P4
have identical neighborhoods outside their own pair.
So there is no P4 in this case either.

If a clique type in a C7 blow-up has two vertices p,q,
the four original representatives of the four nonadjacent
types are common long neighbors of p,q and induce P4.
This contradicts the geometric lemma. Therefore every type
has exactly one vertex. G has seven edges total in this case,
so in particular its r-edge count is at most n.
*/

// Exact combinatorial certificate for the one-vertex extension.
const survivors=[];
for(let mask=0;mask<128;mask++){
  const edge=(i,j)=>i===7?j<7&&!!(mask&(1<<j)):
    j===7?!!(mask&(1<<i)):[1,6].includes(Math.abs(i-j));
  let forbidden=false;
  for(let subset=0;subset<256&&!forbidden;subset++){
    const A=Array.from({length:8},(_,i)=>i).filter(i=>subset&(1<<i));
    if(A.length<4||A.length>6)continue;
    const degrees=A.map(i=>A.filter(j=>edge(i,j)).length).sort((x,y)=>x-y);
    if(A.length===4){
      if(degrees[3]===0||degrees.join()==="1,1,1,3")forbidden=true;
    }
    if(degrees.every(x=>x===2)){
      const component=new Set([A[0]]);
      for(const i of component)for(const j of A)if(edge(i,j))component.add(j);
      if(component.size===A.length)forbidden=true;
    }
  }
  if(!forbidden)survivors.push(mask);
}
const expected=Array.from({length:7},(_,i)=>(1<<i)|(1<<((i+1)%7))|
  (1<<((i+2)%7))).sort((a,b)=>a-b);
assert(JSON.stringify(survivors)===JSON.stringify(expected));
console.log({masks:128,survivors});
