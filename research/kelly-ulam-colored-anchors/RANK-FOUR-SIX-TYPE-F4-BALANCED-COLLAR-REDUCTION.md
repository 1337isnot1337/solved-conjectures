# Balanced six-site shores: literal swap except for two collar patterns

29 December 2026. Restricted structural progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the residual nonscalar 6g reflection, a balanced six-site shore has a literal three-pair swap preserving its induced graph. That swap realizes the whole parent discrepancy unless some unchanged exterior vertex is attached to exactly one entire sign triple and to none of the other. If both shores have six sites and balanced signs, in the specified nonfixed-omitted-column defect branch the opposite-shore binary block has uniform unchanged two-by-two type blocks and checkerboard changed blocks. A finite exact column-alphabet certificate proves the latter independent of the number of exterior vertices. This is not a resolution of the nonscalar branch or general conjecture. Self-audited, no independent review/formal verification, no priority claim.

## 1. The balanced shore reflection is almost a literal swap

Use the [six-site full-support theorem](RANK-FOUR-SIX-TYPE-F4-SIX-SHORE-CYCLES.md). Suppose R is a six-site shore, with three size-two projective types. Orient the three row representatives so their sum is zero (two independent axes and the negative of their sum). Since R is perpendicular to ones, the sum of the signs within each type has the same value. Here consider the balanced case where that value is zero, i.e. within each type one site has each actual sign. Label the three positive representatives in order as the first sign triple, and their matched negatives as the second. In these coordinates

    R={(x,-x): x in R^3, sum x=0}.

Let q_R be the reflection negating R and fixing its perpendicular in the six-coordinate space, and P the literal permutation exchanging the two sites in each type (swapping the triples coordinatewise). For two three-vectors a,b write d=(sum a-sum b)/3. Direct orthogonal projection onto R gives

    q_R(a,b)=(b+d 1,a-d 1).

In particular q_R equals P on the four-dimensional space of vectors of sum zero on each triple, and fixes the two-dimensional triple-constant space pointwise.

For a binary column (a,b), q_R(a,b) is binary exactly when d is an integer: any nonintegral d gives nonintegral entries, and d=0,1,-1 respectively gives equal triple weights or the two extreme columns (111,000), (000,111). In the equal-weight case q_R(a,b)=P(a,b). The extremes are fixed by q_R and exchanged by P. All other vertices' binary adjacency columns on these six coordinates belong to this alphabet, because the full reflection fixing the opposite shore and the exterior conjugates the two simple parent adjacencies.

The alphabet has 22 columns: the 20 equal-weight binary pairs (sum of squared binomial coefficients for three coordinates) and the two extremes. Of these, 12 are active, namely the equal-weight pairs a!=b, and the other ten are unchanged, consisting of the eight columns a=b and both extremes.

## 2. The pair swap preserves the induced shore graph

Let H be the six-by-six induced adjacency on the shore. Since the full reflection conjugates A to A' and the discrepancy is cross-only, q_R commutes with H. By existence of a full-support omission on the opposite shore, the earlier six-site theorem gives an actual card permutation whose right restriction U_R is either one six-cycle or two three-cycles entirely on this shore. It must commute with H: on this survivor coordinate set A and A' have the same induced graph. By the zero-sum row group condition of that theorem, each triangle or each parity triple has all three types with the same oriented signs within the group. As the present shore is balanced, these two triples are exactly its two sign triples.

Thus the four-dimensional triple-zero-sum space is the skew range of U_R, and the triple-constant space is its orthogonal complement. Both are H-invariant because H commutes with U_R and its transpose. On the triple-zero-sum space, P equals q_R, so it commutes with H there.

Within each sign triple H induces either an empty graph or a triangle: the restriction of U_R or U_R² (as appropriate) is a transitive three-cycle on that triple and preserves the induced adjacency. Its diagonal block therefore acts on the corresponding two-dimensional zero-sum space by scalar 0 or -1 respectively. Since H commutes with P on the full triple-zero-sum space, these two diagonal block scalars must be equal: P exchanges those two subspaces, and commuting identifies the diagonal compressions under that exchange. Consequently the two sign triples have the same internal degree, either zero or two. On the orthonormal triple-constant basis, the H restriction is a symmetric two-by-two matrix with these equal diagonal entries, so it commutes with P's exchange matrix. This proves PH=HP on the entire shore.

Extend P by identity outside the shore. It preserves the internal graph and transforms each cross column to its reflected version except the two extreme columns. These extreme columns cannot occur at any opposite-shore active vertex, because every such vertex has a nonzero discrepancy row (invertible cross block and nonzero row type). Thus only unchanged exterior vertices can obstruct this literal isomorphism. If neither extreme occurs, P conjugates A to A', proving reconstruction. This conclusion holds irrespective of the opposite shore's sign pattern or whether its size is six or eight.

A further necessary restriction when a full-support card uses a six-cycle: its U_R swaps the two sign triples, so the residual b_R=q_R U_R exchanges the two extreme columns (q_R fixes both). The actual card permutation preserves the shore as a coordinate set and acts on all other survivors by an involution. Therefore the multiset of survivor cross columns is preserved by b_R, including the two extreme columns. The omitted vertex is active and hence not extreme. The two exterior extreme multiplicities must thus be equal. A nonisomorphic candidate with a balanced six-site shore has at least one extreme, and if it has such a six-cycle card then it has at least one of each.

## 3. The six-by-six balanced cross block

Now suppose both shores have three size-two balanced types, twelve active sites. Index the opposite types by the type on this shore on which their discrepancy row vanishes. The leading discrepancy towards this right shore from each opposite type has first-triple values one +1, one -1 and one zero; the second-triple values are their negatives. Up to orientation of the two opposite sites, the first-triple directions are

    d_i=e_(i+1)-e_(i+2), i=0,1,2 (indices modulo 3),

and their opposites. Each of these six directed discrepancies occurs exactly once because the opposite shore also has balanced two-site types. A binary active column of each direction has just two possibilities, distinguished by the common bit (0 or 1) at the unchanged type's pair. Indeed all four changed entries are forced by sign of the discrepancy and the other two are equal, from the equal-weight characterization in section 1. Thus the six active columns have exactly 64 binary profiles. This concerns only a column alphabet, not total parent graph order.

For any full-support omitted v of a left type, U_R is an actual six-cycle or two triangles, and b_R=q_R U_R is symmetric by the prior theorem. Since b_R is an orthogonal involution, the cross-column multiset after omission v is invariant under b_R. To check this, let c_v be the old binary column into the right shore, and V the actual outside survivor permutation. The card equality U A_card U^T=q A_card q with right block U_R and outside block V implies b_R sends the old columns into themselves by V. If b_R c_v=c_v, extend the card permutation by fixing the omitted vertex: the missing column into the right shore is then matched correctly. This alone does not guarantee the missing incidences within the outside coordinate set are matched, so we do **not** use that condition to infer graph isomorphism. Instead the full-support rational points of v yield the following stronger obstruction to a fixed column.

The full walk response and the leading degree data are not enough by themselves to rule out b_R c_v=c_v. Consequently the count test below is explicitly conditional on a defect: both full-support deletions of at least one opposite type have actual matching permutations for which b_R does not fix their omitted cross column. The conditional statement is useful for the nontrivial cross-block defect branch; the complementary case of a fixed cross column requires a separate check of outside incidences. We make no assumption that the cross-block defect branch exhausts all nonisomorphic candidates.

Under that condition, the two omitted signed sites of *every* opposite type have the same common unchanged bit. Hence each of the three unchanged two-by-two type blocks is constant. The six changed blocks are checkerboards from the signed discrepancy. The following exact certificate establishes precisely this implication.

## 4. Exact column-alphabet certificate for the defect branch

This self-contained JavaScript uses only integers. It lists the 22 admissible binary columns, all actual six-permutations of the two allowed cycle structures, and tests symmetry of the integer matrix 3 q_R U_R. There are eight such symmetric residual actions in this balanced case. Each permutes the alphabet, as the code checks.

On a full cross-column multiset let n_x be the multiplicity of column x. For omission of active column c, invariant counts require

    n_x-1_(x=c) = n_(b_R x)-1_(b_R x=c)

for every alphabet element x. The assumed defect also requires b_R c!=c. Under our six balanced active columns the active counts are 0 or 1. Other counts are arbitrary nonnegative integers: they count exterior attachments. Truncating only these neutral counts at one preserves every displayed equality, since none is decremented and each equality with an active count matches 0 or 1. Thus testing all ten neutral presence masks is a necessary compatibility test for *arbitrary* exterior multiplicities. We do not assume any upper bound on the exterior size.

```js
const enc=a=>a.reduce((s,x,i)=>s+(x<<i),0);
const bits=n=>Array.from({length:6},(_,i)=>n>>i&1);
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
function q3(a){
  let d=a.slice(0,3).reduce((x,y)=>x+y,0)
        -a.slice(3).reduce((x,y)=>x+y,0);
  return a.map((_,i)=>i<3?3*a[i+3]+d:3*a[i-3]-d);
}
const good=Array.from({length:64},(_,i)=>bits(i))
 .filter(a=>q3(a).every(x=>x===0||x===3)).map(enc);
const ix=x=>good.indexOf(x);
const perms=a=>a.length?a.flatMap((x,i)=>perms(a.slice(0,i)
 .concat(a.slice(i+1))).map(b=>[x,...b])):[[]];
function push(p,a){let b=Array(6);a.forEach((x,i)=>b[p[i]]=x);return b}
function lengths(p){
  const seen=new Set(),out=[];
  for(let i=0;i<6;i++)if(!seen.has(i)){
    let j=i,k=0;while(!seen.has(j)){seen.add(j);j=p[j];k++}
    out.push(k)
  }return out.sort((a,b)=>a-b).join(',');
}
const actions=[];
for(const p of perms([0,1,2,3,4,5])){
  if(!['6','3,3'].includes(lengths(p)))continue;
  const cols=Array.from({length:6},(_,i)=>q3(push(p,bits(1<<i))));
  if(!cols.every((c,i)=>c.every((x,j)=>x===cols[j][i])))continue;
  const map=good.map(x=>{
    const b=q3(push(p,bits(x)));
    if(!b.every(x=>x===0||x===3))throw Error('nonbinary');
    const y=enc(b.map(x=>x/3));
    if(ix(y)<0)throw Error('alphabet not preserved');
    return ix(y)
  });
  if(!map.every((j,i)=>map[j]===i))throw Error('not involution');
  actions.push(map)
}
const dirs=[];
for(let i=0;i<3;i++)for(const s of [1,-1]){
  let d=Array(6).fill(0);d[(i+1)%3]=s;d[(i+2)%3]=-s;
  for(let j=0;j<3;j++)d[j+3]=-d[j];
  const ds=good.filter(x=>eq(q3(bits(x)).map((v,k)=>v-3*bits(x)[k]),
                              d.map(v=>3*v)));
  ds.sort((x,y)=>bits(x)[i]-bits(y)[i]);
  if(ds.length!==2||bits(ds[0])[i]!==0||bits(ds[1])[i]!==1)
    throw Error('bad direction');
  dirs.push(ds.map(ix))
}
const active=new Set(dirs.flat()),neutral=good.map((_,i)=>i)
 .filter(i=>!active.has(i));
if(good.length!==22||actions.length!==8||active.size!==12||neutral.length!==10)
 throw Error('bad alphabet');
const pass=[];
for(let m=0;m<64;m++){
 let chosen=dirs.map((d,k)=>d[(m>>k)&1]);
 let ok=false;
 for(let e=0;e<(1<<neutral.length)&&!ok;e++){
   let n=Array(good.length).fill(0);
   chosen.forEach(i=>n[i]=1);
   neutral.forEach((i,k)=>n[i]=(e>>k)&1);
   const feasible=chosen.map(c=>actions.some(map=>map[c]!==c&&
      n.every((v,x)=>v-(x===c?1:0)===n[map[x]]-(map[x]===c?1:0))));
   ok=[0,1,2].some(i=>feasible[2*i]&&feasible[2*i+1]);
 }
 if(ok)pass.push(m)
}
console.log(pass); // [0,3,12,15,48,51,60,63]
if(!eq(pass,[0,3,12,15,48,51,60,63])||pass.length!==8)
 throw Error('unexpected profiles');
```

The eight possible masks have equal bits in each consecutive plus/minus direction pair. This establishes the stated uniform unchanged blocks in the specified defect branch. It is a finite exact compatibility proof about 22 binary column shapes with unrestricted count variables, not a search of finite parent graph orders. Whether any surviving profile admits equal ordinary decks remains open.

## 5. Audit, sources and next steps

The literal swap criterion (sections 1–2) needs only one balanced six-site shore and is unconditional under the preceding full-support theorem. The exact cross-profile restriction (sections 3–4) is conditional on both signed deletions of one full-support opposite type having a nonfixed omitted cross column under their respective residual actions. A fixed cross column is not automatically a full isomorphism because the deleted vertex's incidences outside the shore also need to match; that unresolved extension case is kept explicit. The proof of shore-internal swap uses invariance of the triple-zero-sum space and equality of internal triple blocks, not an unproved symmetry of arbitrary exterior. The count truncation preserves all relevant omitted-card equalities and avoids a bound on exterior size. The finite certificate was run directly.

The signed core classification is [Stanić's Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). Compare [Abiad–Brouwer–Haemers, Godsil–McKay switching and isomorphism](https://arxiv.org/abs/1406.4170), [Zhu–Yue reciprocal WQH, 2609.36895](https://arxiv.org/abs/2609.36895), and [Farrugia 2612.33579](https://arxiv.org/abs/2612.33579) in the renewed Dec 29 review: these address switching or walk-equivalent graph structures, not this full ordinary-deck restricted cycle/column argument. Earlier [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) low-corank routes credited, retained proof unavailable. No exact prior theorem or accepted general resolution located in the bounded source review; priority uncertain.

The remaining nonscalar 6g case is not resolved. Next treat the extreme exterior columns and the fixed-cross-column extension case, then use overlapping deletions. Keep on research pending independent review.
