# Exact structural ledger of the proper rank-four signed discrepancy cores

28 December 2026. Research navigation for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This is a finite structural classification of projective signed cores, **not** a numerical check of parent graph orders, nor a proof of reconstruction for every listed core. Each template allows arbitrary positive signed blowup multiplicities and arbitrary unchanged exterior. The classification is from Stanić; the ledger organizes its proper induced subcores for the ordinary-deck argument. No priority or independent-review claim.

## 1. Coverage and equivalence

At full walk corank four and rank-four discrepancy D, collapse projectively proportional nonzero rows into signed twin types. By [Stanić, Theorem 4.3 and Figure 1](https://amc-journal.eu/index.php/amc/article/download/3666/2272), every connected rank-four core is a rank-four induced subcore of F1–F6, up to signed switching isomorphism. The disconnected case consists of two rank-two connected components (each has only two signed projective types); hence it is a separate four-type branch. The maximal F1,F2,F3,F4,F5,F6 and the eight-type F6 subcores have already been handled in research. F1,F2 have four vertices; the only five-type F3 case is its full conference graph. Thus any proper connected five-to-seven-type core is represented by a rank-four connected induced subset of F4,F5,F6.

Use the row-coordinate and bilinear-form representations in [F4/F5 pencils](RANK-FOUR-F4-F5-PENCILS.md) and the [F6 grid theorem](RANK-FOUR-NINE-TYPE-EXCLUSION.md); F6 has row-major order of the three-by-three tensor lines. The script below spells out all matrices. For a subset of these projective lines to be a rank-four core it must span the four-dimensional coordinate space, since the bilinear form is nonsingular and rank equals four precisely in that case. Distinct row evaluations cannot become proportional after restriction to a spanning subset: equality of the two restricted rows up to a factor annihilates the spanning evaluations under a nonsingular form and would imply original proportionality.

Signed switching of a template is absorbed into its signed indicator columns, not performed on the original simple adjacency. For this reconstruction target we may also identify a core with its negative: exchange A,A' in the hypothesis to replace D by -D. The ledger reports both switching-isomorphism counts and counts after that global-sign equivalence.

Let qdim denote the dimension of the space of symmetric four-by-four coefficient matrices H satisfying a^T H a=0 at every selected row evaluation a. This is the exact space of zero-diagonal symmetric operators supported on K for any nonempty blowup sizes. Let minSupport denote the least number of nonempty row types on which a nonzero K vector can have support. It equals the smallest k for which some deletion of k row evaluations makes the remaining evaluation span have rank less than four.

## 2. Remaining templates

Each representative is a zero-based increasing list of retained row indices, e.g. F4:0123467. Count is the number of candidate subsets across the three source templates in its equivalence class, not a graph count. The full F3 conference core is additional to the five-type table, already handled.

| Types | Switching classes | Up to global sign | Candidate subsets |
|---:|---:|---:|---:|
| 5 | 10 | 8 | 194 |
| 6 | 13 | 11 | 131 |
| 7 | 7 | 6 | 51 |

| ID | Representative | Count | qdim | minSupport | Status |
|---|---|---:|---:|---:|---|
| 5a | F4:01236 | 56 | 5 | 1 | [excluded](RANK-FOUR-F4-LEAF-CUBIC-MOMENT.md) |
| 5b | F4:01246 | 48 | 5 | 1 | [scalar excluded, two nonscalar cut templates](RANK-FOUR-F4-5B-SPECTRAL-CUT-REDUCTION.md); [three-root branch reconstructs](RANK-FOUR-F4-5B-THREE-ROOT-CLOSURE.md); [four-simple template reduced to two nonsingleton families](RANK-FOUR-F4-5B-FOUR-ROOT-PROFILE-REDUCTION.md); [unequal family reconstructed](RANK-FOUR-F4-5B-UNEQUAL-CIRCUIT-EXTENSION.md); [entire 5b reconstructed](RANK-FOUR-F4-5B-ALLTWO-CLOSURE.md) |
| 5c | F4:01346 | 50 | 5 | 1 | [scalar closed](RANK-FOUR-F4-5C-SCALAR-CLOSURE.md); [both leaves at most four](RANK-FOUR-F4-5C-LEAF-SUPPORT-BOUND.md); [opposite shore at most eight](RANK-FOUR-F4-5C-R-SUPPORT-EIGHT-BOUND.md); [1,800 nonscalar tuples, all eight-site shores balanced](RANK-FOUR-F4-5C-EXACT-QUARTERTURN-PROFILES.md); [all double-four closed, 104 unequal tuples](RANK-FOUR-F4-5C-DOUBLE-FOUR-CLOSURE-AND-UNEQUAL-MOMENTS.md); [all pure-high excluded, 88 unequal tuples](RANK-FOUR-F4-5C-PURE-HIGH-CLOSURE.md); [active four-site bound, 64 unequal tuples](RANK-FOUR-F4-5C-ACTIVE-FOUR-BOUND.md); [entire 5c excluded](RANK-FOUR-F4-5C-FINAL-UNEQUAL-CLOSURE.md) |
| 5d | F4:01256 | 12 | 5 | 1 | [excluded](RANK-FOUR-F4-LEAF-CUBIC-MOMENT.md) |
| 5e | F4:02456 | 8 | 5 | 1 | [excluded](RANK-FOUR-F4-LEAF-CUBIC-MOMENT.md) |
| 5f | F4:12456 | 8 | 5 | 1 | [scalar closed](RANK-FOUR-F4-MIXED-SINGLETON-CLOSURE.md); [all l2 closed](RANK-FOUR-F4-MIXED-SINGLETON-DECOUPLED-CLOSURE.md); [leaves at most four](RANK-FOUR-F4-LEAF-FOUR-SITE-BOUND.md); [unequal-leaf quarter-turn](RANK-FOUR-F4-TINY-LEAF-QUARTER-TURN.md); [exterior moments](RANK-FOUR-F4-TINY-LEAF-EXTERIOR-MOMENTS.md); [alternating transfer](RANK-FOUR-F4-TINY-LEAF-ALTERNATING-RESOLVENT.md); [double-four coupling](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-CYCLE-BOUND.md); [high mixed trace gap](RANK-FOUR-F4-HIGH-MIXED-TRACE-IDENTITY.md); [coupled double-four closure](RANK-FOUR-F4-DOUBLE-FOUR-COUPLED-HIGH-CLOSURE.md); [all high mixed excluded, fully decoupled double-four](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-MOMENT-DECOUPLING.md); [coprime pencils and pure skew bound](RANK-FOUR-F4-DECOUPLED-COPRIME-AND-PURE-SKEW.md); [all double-four closed](RANK-FOUR-F4-DOUBLE-FOUR-R-SUPPORT-CLOSURE.md); [all unequal mixed omissions decouple](RANK-FOUR-F4-UNEQUAL-ALL-MIXED-DECOUPLING.md); [active R support four, large-k 5f excluded](RANK-FOUR-F4-UNEQUAL-ACTIVE-R-SUPPORT.md); [entire 5f excluded](RANK-FOUR-F4-UNEQUAL-TINY-OMISSION-CLOSURE.md) |
| 5g | F4:02467 | 11 | 5 | 2 | [scalar closed](RANK-FOUR-F4-5G-SCALAR-BOWTIE-CLOSURE.md); [entire 5g reconstructed](RANK-FOUR-F4-5G-SIMPLE-POLE-CLOSURE.md) |
| 5h | F5:23567 | 1 | 5 | 1 | [scalar closed](RANK-FOUR-F5-5H-SCALAR-CLOSURE.md); [decoupled size reduction](RANK-FOUR-F5-5H-DECOUPLING-AND-REDUCTION.md); [C4 × C2 extension group](RANK-FOUR-F5-5H-COMMON-EXTENSION-GROUP.md); [entire 5h reconstructed](RANK-FOUR-F5-5H-RESIDUAL-RESOLVENT-CLOSURE.md) |
| 6a | F4:012346 | 48 | 4 | 1 | [excluded](RANK-FOUR-SIX-TYPE-ISOLATED-LEAF-PENCILS.md) |
| 6b | F4:012356 | 6 | 5 | 1 | [excluded](RANK-FOUR-F4-LEAF-CUBIC-MOMENT.md) |
| 6c | F4:012456 | 8 | 4 | 1 | [excluded](RANK-FOUR-SIX-TYPE-ISOLATED-LEAF-PENCILS.md) |
| 6d | F4:023456 | 8 | 4 | 1 | [excluded](RANK-FOUR-SIX-TYPE-ISOLATED-LEAF-PENCILS.md) |
| 6e | F4:123456 | 4 | 5 | 1 | [scalar closed](RANK-FOUR-F4-LEAF-SCALAR-REDUCTION.md); [leaves at most four](RANK-FOUR-F4-LEAF-FOUR-SITE-BOUND.md); [unequal-leaf quarter-turn](RANK-FOUR-F4-TINY-LEAF-QUARTER-TURN.md); [exterior moments](RANK-FOUR-F4-TINY-LEAF-EXTERIOR-MOMENTS.md); [alternating transfer](RANK-FOUR-F4-TINY-LEAF-ALTERNATING-RESOLVENT.md); [double-four coupling](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-CYCLE-BOUND.md); [high mixed trace gap](RANK-FOUR-F4-HIGH-MIXED-TRACE-IDENTITY.md); [coupled double-four closure](RANK-FOUR-F4-DOUBLE-FOUR-BOTH-HIGH-CLOSURE.md); [all high mixed excluded, fully decoupled double-four](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-MOMENT-DECOUPLING.md); [coprime pencils and pure skew bound](RANK-FOUR-F4-DECOUPLED-COPRIME-AND-PURE-SKEW.md); [double-four six-site R collar](RANK-FOUR-F4-DOUBLE-FOUR-R-SUPPORT-CLOSURE.md); [exact skew rank four at g-leaf omissions](RANK-FOUR-F4-SIX-COLLAR-LEAF-CYCLE-BOUND.md); [skew lifting forces a single six-cycle](RANK-FOUR-F4-SIX-COLLAR-SKEW-LIFTING.md); [all double-four excluded](RANK-FOUR-F4-DOUBLE-FOUR-SIX-COLLAR-CLOSURE.md); [all unequal mixed omissions decouple](RANK-FOUR-F4-UNEQUAL-ALL-MIXED-DECOUPLING.md); [active R support four](RANK-FOUR-F4-UNEQUAL-ACTIVE-R-SUPPORT.md); [all R collar six sites, coupled tiny omissions two triangles](RANK-FOUR-F4-UNEQUAL-TINY-OMISSION-CLOSURE.md); [both zero-coupling orientations excluded](RANK-FOUR-F4-UNEQUAL-ZERO-COUPLING-CLOSURE.md); [entire 6e excluded](RANK-FOUR-F4-COUPLED-UNEQUAL-6E-CLOSURE.md) |
| 6f | F4:012467 | 40 | 4 | 2 | [scalar reflection or exceptional three-root pencil with saturated blocks](RANK-FOUR-SIX-TYPE-F4-6F-PENCIL-DICHOTOMY.md); [scalar signed supports at most four, unequal matching flags](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-SUPPORT.md); [scalar both-four excluded](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-BOTH-FOUR-CLOSURE.md); [entire scalar branch excluded by three-label reciprocity](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-TINY-RECIPROCITY.md); [entire 6f excluded](RANK-FOUR-SIX-TYPE-F4-6F-EXCEPTIONAL-ROTATION-CLOSURE.md) |
| 6g | F4:013467 | 7 | 4 | 2 | [nonscalar reflection, each shore at most eight](RANK-FOUR-SIX-TYPE-F4-NONSCALAR-SHORE-BOUND.md); [paired sign and two-full-type profile reduction](RANK-FOUR-SIX-TYPE-F4-FULL-SUPPORT-PROFILE-REDUCTION.md); [all split eight-shore excluded](RANK-FOUR-SIX-TYPE-F4-SPLIT-EIGHT-SHORE-CLOSURE.md); [coupled eight-shore excluded, both-six only](RANK-FOUR-SIX-TYPE-F4-COUPLED-EIGHT-SHORE-CLOSURE.md); [shared induced shore, 210 remaining](RANK-FOUR-SIX-TYPE-F4-SHARED-INDUCED-SHORE-REDUCTION.md); [joint exterior mates, twelve balanced profiles](RANK-FOUR-SIX-TYPE-F4-JOINT-EXTERIOR-MATE-REDUCTION.md); [entire 6g excluded](RANK-FOUR-SIX-TYPE-F4-CANONICAL-TWO-CARD-CLOSURE.md) |
| 6h | F4:024567 | 1 | 4 | 2 | [nonzero-diagonal pencil excluded](RANK-FOUR-SIX-TYPE-F4-6H-PENCIL-RESIDUE-DICHOTOMY.md); [decoupled support reduction](RANK-FOUR-SIX-TYPE-F4-6H-DECOUPLED-SUPPORT.md); [scalar and ten-site excluded, two canonical nonscalar cores](RANK-FOUR-SIX-TYPE-F4-6H-MIXED-CARD-PROFILE-REDUCTION.md); [entire 6h reconstructed by exterior automorphism extension](RANK-FOUR-SIX-TYPE-F4-6H-EXTERIOR-AUTOMORPHISM-CLOSURE.md) |
| 6i | F5:023567 | 2 | 4 | 1 | [reconstructed](RANK-FOUR-SIX-TYPE-F5-ARMS.md) |
| 6j | F5:234567 | 1 | 4 | 1 | [reconstructed](RANK-FOUR-SIX-TYPE-F5-CLOSURE.md) |
| 6k | F6:123567 | 6 | 4 | 2 | [scalar and three-root branches closed](RANK-FOUR-SIX-TYPE-F6-6K-PRISM-PENCIL.md); [entire 6k excluded](RANK-FOUR-SIX-TYPE-F6-6K-FOUR-SIMPLE-CLOSURE.md) |
| 7a | F4:0123456 | 8 | 4 | 1 | [excluded](RANK-FOUR-F4-MISSING-FK-EXCLUSION.md) |
| 7b | F4:0123467 | 20 | 3 | 2 | [reconstructed](RANK-FOUR-F4-MISSING-MIXED-RECONSTRUCTION.md) |
| 7c | F4:0124567 | 2 | 3 | 2 | [reconstructed](RANK-FOUR-F4-MISSING-H-RECONSTRUCTION.md) |
| 7d | F5:0123567 | 1 | 4 | 1 | [excluded](RANK-FOUR-F5-MISSING-H-RECONSTRUCTION.md) |
| 7e | F5:0234567 | 2 | 4 | 1 | [reconstructed](RANK-FOUR-F5-MISSING-K-RECONSTRUCTION.md) |
| 7f | F6:0123567 | 18 | 3 | 2 | [excluded](RANK-FOUR-SEVEN-GRID-MIXED-ROOT-EXCLUSION.md) |

In particular 7b covers both F4 omissions of an h±k mixed type and the eighteen F6 two-cell omissions in one row or column. The F6 two-cell omissions in different rows and columns have two switching classes of nine each, merged by global sign as 7f. This follows from the explicit signed-isomorphism calculation, not simply the unsigned grid symmetry (an odd permutation in one tensor factor can reverse all signs).

## 3. Reproducible exact certificate

The following self-contained JavaScript enumerates only the induced subsets of the three published templates. It uses exact integer elimination (BigInt row operations preserving rank) and canonical switching codes. For each ordering of vertices, choose the deterministic breadth-first spanning tree starting at its first vertex, traversing neighbors in order. There is a unique switching up to global sign making every tree edge positive. Its normalized upper-triangle code therefore identifies the switching class for that ordering; minimizing over all permutations identifies precisely switching isomorphism. Repeating for the full negative gives the global-sign variant. The ranks of the candidate row matrices and quadratic constraint rows are exact; no floating point predicates are used. It was run directly and matched a separate backtracking signed-isomorphism grouping.

```js
const F4=[[0,0,0,1],[0,0,1,0],[0,1,-1,0],[0,1,0,0],[0,1,0,1],[0,1,1,0],[1,0,0,0],[1,0,1,0]];
const F5=[[0,0,0,1],[0,0,1,0],[0,1,-1,0],[0,1,0,-1],[0,1,0,0],[0,1,0,1],[0,1,1,0],[1,0,0,0]];
const ab=[[1,0],[0,1],[-1,-1]], F6=ab.flatMap(a=>ab.map(b=>a.flatMap(x=>b.map(y=>x*y))));
const M4=[[0,1,0,-1],[1,0,0,0],[0,0,0,1],[-1,0,1,0]],M5=[[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]],M6=[[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]];
function rank(A){A=A.map(r=>r.map(BigInt));let row=0;for(let c=0;c<(A[0]?.length||0);c++){let i=A.findIndex((r,j)=>j>=row&&r[c]!==0n);if(i<0)continue;[A[i],A[row]]=[A[row],A[i]];for(let j=row+1;j<A.length;j++){if(A[j][c]===0n)continue;let a=A[row][c],b=A[j][c];A[j]=A[j].map((x,k)=>a*x-b*A[row][k]);}row++;}return row}
function subsets(n,k){return Array.from({length:1<<n},(_,m)=>Array.from({length:n},(_,i)=>i).filter(i=>m>>i&1)).filter(a=>a.length===k)}
function perms(a){return a.length===0?[[]]:a.flatMap((x,i)=>perms(a.slice(0,i).concat(a.slice(i+1))).map(b=>[x,...b]))}
function connected(A){let seen=new Set([0]);for(let i of seen)A[i].forEach((x,j)=>{if(x)seen.add(j)});return seen.size===A.length}
function bil(a,b,M){return a.reduce((s,x,i)=>s+x*b.reduce((t,y,j)=>t+y*M[i][j],0),0)}
function keys(A,ps){const n=A.length;let pos=null,neg=null;for(let p of ps)for(let g of [1,-1]){let s=Array(n).fill(0);s[0]=1;let q=[0];for(let i of q)for(let j=0;j<n;j++)if(!s[j]&&A[p[i]][p[j]]){s[j]=s[i]*g*A[p[i]][p[j]];q.push(j)}let z="";for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)z+=String(1+g*s[i]*s[j]*A[p[i]][p[j]]);if(g===1&&(pos===null||z<pos))pos=z;if(g===-1&&(neg===null||z<neg))neg=z;}return [pos,pos<neg?pos:neg]}
let out=[];
for(let n=5;n<=7;n++){
 let ps=perms([...Array(n).keys()]), signed=new Set(), classes=new Map();
 for(let [lab,F,M] of [["F4",F4,M4],["F5",F5,M5],["F6",F6,M6]]) for(let ids of subsets(F.length,n)){
  let rows=ids.map(i=>F[i]); if(rank(rows)!==4)continue;
  let A=rows.map(a=>rows.map(b=>bil(a,b,M))); if(!connected(A))continue;
  let [k,k2]=keys(A,ps);signed.add(k);
  if(!classes.has(k2)){
   let quad=rows.map(a=>a.flatMap((x,i)=>a.slice(i).map(y=>x*y)));
   let m=n;for(let k=1;k<=n;k++){if(subsets(n,n-k).some(S=>rank(S.map(i=>rows[i]))<4)){m=k;break}}
   classes.set(k2,{rep:lab+":"+ids.join(""),count:0,qdim:10-rank(quad),minSupport:m})
  }
  classes.get(k2).count++;
 }out.push({n,switchClasses:signed.size,classes:[...classes.values()]})
}

console.log(JSON.stringify(out,null,2));
```

The code verifies the finite organization of **structural types** only. The result of reconstructing any given type must still be proved for arbitrary multiplicities and exterior. The six completed seven-type proofs do that. The 7e reduction and final conjugate-rotation obstruction close its last two-site branch. The isolated-leaf pencil theorem excludes 6a, 6c and 6d and decouples 6i and 6j. The subsequent F5 arm theorem reconstructs 6i and bounds 6j; the minimal signed-cycle and extension dimension theorem then reconstructs 6j. The cubic diagonal-moment theorem excludes 6b and 5a/5d/5e; it also gives the two-shore reflection and active-support bounds for 6e and 5f. The [leaf-pair support reduction](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md) further forces (4,4) if both leaves are large, or (2,m) up to exchange with m at most eight; scalar nontrivial branches have (2,4). The [scalar leaf-reduction theorem](RANK-FOUR-F4-LEAF-SCALAR-REDUCTION.md) closes all scalar 6e and reduces scalar 5f to a ten-site mixed-coupling remainder. Both nonscalar cores remain open. The bipartite-pencil theorem splits and bounds 6g into reflection and scalar alternatives; the subsequent odd-size reconstruction theorem reduces scalar to the all-two pattern and nonscalar to even sizes. The overlapping reciprocity theorem closes the last scalar pattern; only the nonscalar even reflection remainder is open. The subsequent full-support/skew-saturation theorem bounds each nonscalar shore by eight active sites, so each has size triple (2,2,2) or a permutation of (4,2,2). The [eight-site cycle theorem](RANK-FOUR-SIX-TYPE-F4-EIGHT-SHORE-CYCLES.md) forces exactly two alternating four-cycles and a symmetric residual at every full-support deletion facing an eight-site shore; the [six-site cycle theorem](RANK-FOUR-SIX-TYPE-F4-SIX-SHORE-CYCLES.md) forces one six-cycle or two triangles entirely on the six-site shore, also with symmetric residual. All full-support deletions are thereby structurally constrained. The [balanced collar reduction](RANK-FOUR-SIX-TYPE-F4-BALANCED-COLLAR-REDUCTION.md) reconstructs any balanced six-site shore without an extreme exterior attachment, and gives a conditional finite cross-column profile theorem when both shores are balanced six-site and a full-support type has two nonfixed omitted columns. The later joint exterior-mate and canonical two-card cancellation theorems close the entire 6g nonscalar branch. The final unequal-5c square compression and joint column-count theorem closes the last proper five-type class. The earlier open statuses in this historical paragraph are superseded by the table. All eight proper five-type, eleven six-type and six seven-type classes are now closed. The four-type connected path, unbalanced four-cycle, disconnected pair of rectangles and rank-two discrepancies at walk corank four also remain to be handled.

## 4. Attribution and limits

The underlying signed star-complement classification is credited to [Zoran Stanić, Characterization of signed graphs with rank at most four using star complements, accepted July 31 2026](https://doi.org/10.26493/1855-3974.3666.43a). The [ProofAtlas Graph Reconstruction Conjecture record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credits earlier low-corank spectral/finite-core routes and keeps the full problem open. Its retained proof is inaccessible. No claim of novelty for the classification, no complete prior-art priority guarantee, and no independent audit or formal verification of our ordinary-deck proofs yet. The ledger, six closed seven-type branches, the eleven closed six-type branches and all eight closed five-type branches remain on research.
