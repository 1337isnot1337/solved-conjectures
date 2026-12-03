import assert from "node:assert/strict";
/*
Erdos #132 (Erdos–Pach, Erdos–Fishburn Conjecture 4), partial.
Primary: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Proper interval reduction: 36bf7fd3d62faf87095e5b368841baf5fa51c655.

Theorem. Suppose D>L>r are the three largest distances and
L>sqrt(3)r. In the graph G of distances <=r, any pair at graph
distance 3 or 4 has Euclidean distance D; any pair at graph
distance 5 has Euclidean distance L. The existence of any
pair at graph distance >=3 forces D>2r. When D>2r graph
distance 2 also forces Euclidean length L.

Consequently if the largest mutually long subset has size
at most three, and G is connected with graph diameter >=3,
the label (L or D) on *every* nonedge is recoverable from the
graph alone. Its diameter is <=5 since any geodesic with at
least six edges is induced and has an independent four-set.
Thus in the remaining connected proper interval case with
graph diameter >=3, there are no free L/D choices once the
short graph is fixed. This does not bound either multiplicity
by n and does not resolve the conjecture.

Proof. Scale r=1.
1. For an induced P4 p,x,y,q, place x=(0,0), y=(s,0),
0<s<=1. Write a=|p-y| and b=|q-x|, both in {L,D}.
The inequalities |p-x|,|q-y|<=1 give
   q_1-p_1 >= (a^2+b^2-2)/(2s) >= L^2-1 > max(2,L).
Thus |p-q|=D>2. If either a or b were D, then
  2D >= D^2+L^2-2,
which would give (D-1)^2<=3-L^2<0. Hence a=b=L.
It follows that every graph-distance-three pair has label D
and, whenever D>2, every graph-distance-two pair has label L
by the triangle inequality on its length-two path.

2. For an induced P5 with vertices x0 through x4, suppose its
ends have length L. Then (x0,x2,x4) is an equilateral triangle
of side L. The point x1 is within 1 of x0 and x2 and at distance
D from x4 by the first P4. The lens belonging to side x0-x2
lies within sqrt(1-L^2/4) of that side's midpoint (average
the squared distances to its endpoints). The distance from
the opposite vertex to this midpoint is sqrt(3)L/2. Their
sum is <=2 by Cauchy–Schwarz, contrary to D>2. If L>2 the
lens is already empty. Thus the P5 ends have label D.

3. For an induced P6 x0 through x5, suppose its ends have
label D. Then all four cross pairs between {x0,x1} and
{x4,x5} have label D, by steps 1 and 2 for the other three.
Two circles of radius D with centers x0,x1, at separation
<=1<D, have their two intersection points at mutual
distance >=sqrt(3)D>D. They cannot be x4,x5 of the same set.
Thus the P6 ends have label L.

A shortest path is induced, so the rules hold for graph
distance. A six-vertex segment of a regular heptagon realizes
all four rules on one configuration; in particular the
length-five exception cannot be discarded.
*/

// Replay the exact label implications on an induced six-vertex path.
const N=6, pairs=[];
for(let i=0;i<N;i++)for(let j=i+2;j<N;j++)pairs.push([i,j]);
let survivors=[];
for(let m=0;m<(1<<pairs.length);m++){
  const labels=new Map(pairs.map(([i,j],k)=>[i*N+j,(m>>k)&1])); // D=1
  const d=(i,j)=>labels.get(i*N+j);
  let ok=true;
  for(let i=0;i+3<N;i++)
    if(d(i,i+2)||d(i+1,i+3)||!d(i,i+3))ok=false;
  for(let i=0;i+4<N;i++)if(!d(i,i+4))ok=false;
  if(d(0,4)&&d(1,4)&&d(1,5)&&d(0,5))ok=false;
  if(ok)survivors.push(pairs.map(([i,j])=>d(i,j)));
}
assert(survivors.length===1);
assert(pairs.every(([i,j],k)=>survivors[0][k]===Number([3,4].includes(j-i))));
// Realizability regression, not part of the analytic proof.
const chord=k=>2*Math.sin(Math.PI*k/7);
assert(chord(2)>Math.sqrt(3)*chord(1));
assert(Math.abs(chord(5)-chord(2))<1e-12);
assert(Math.abs(chord(4)-chord(3))<1e-12);
console.log({labelings:1<<pairs.length, survivors:survivors.length});
