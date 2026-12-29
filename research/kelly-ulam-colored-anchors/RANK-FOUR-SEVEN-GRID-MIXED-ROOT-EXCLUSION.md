# The disjoint mixed-root seven-grid branch is impossible

29 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At full all-ones walk corank four and rank-four aligned adjacency difference, the last seven-type signed tensor-grid class 7f is impossible. This closes the remaining disjoint mixed-root branch of [the seven-grid pencil](RANK-FOUR-SEVEN-GRID-PENCIL.md), after its scalar exclusion and [the shared-root exclusion](RANK-FOUR-SEVEN-GRID-SHARED-ROOT-EXCLUSION.md). In particular **all six seven-type signed projective core classes have now been handled**, with arbitrary signed blowup multiplicities and arbitrary unchanged exterior. This is a restricted theorem, not the full corank-four or general Kelly–Ulam theorem. The structural reduction uses a self-contained exact arithmetic certificate on signed type sizes and four coordinate actions; it does not enumerate parent graphs at any fixed graph order. Written self-audit only, no independent review, formal verification or priority claim.

## 1. Exact eigenvectors for the disjoint mixed-root residue

Use f,h,k,g, type sizes

    [a b x; c 0 w; y z 0]

and squared norms F=a+x+y, G=w+z, H=b+x+z, J=c+y+w as in the pencil reduction. The seven row types are f,h,k,f+h,f+k,k+g,h+g. Each actual member is the indicated row times its sign. Cross products are f·h=x, f·k=y, g·h=z, g·k=w, all positive; the pairs f,g and h,k are perpendicular. All four columns are balanced, vanish off the active sites and form a basis of K. Write D=f odot g-h odot k and

    T=f odot g/p - h odot k/q + R/(2pq) * g odot (g-h-k),

where odot denotes the symmetric dyad. Here p,q have disjoint real roots, R is nonzero of degree at most one, and q roots beta0, beta2 satisfy R(beta0)=0, R(beta2)=-2p(beta2). All four invisible eigenvalues are simple. The q roots are integers.

As in the shared-root proof, complement both graphs and exchange the two parents if necessary; D, K and the deck alignment are unchanged, while the resolvent argument is transformed by t→-t-1, retaining the same pencil form and q-root choices. Thus assume beta0>beta2. Write L=beta0-beta2, B=b+x, C=c+y and

    r=sqrt(B z/(C w)), s=r w/z.

The preceding reduction proves x C=y B, B C w z is a square, and

    L=[B C (w+z)+(B+C) w z]/[2 sqrt(B C w z)].

In particular r=B z/sqrt(B C w z) is positive rational, as is s. The q-only residue formulas give unprimed and primed eigenvectors respectively

    beta0: h+r k,     h-r k;
    beta2: (h-g)-s(k-g),     (h-g)+s(k-g).

Indeed at beta0 the difference of rank-one projectors of the two vectors has exchange coefficient with sign -r, because the corresponding residue is -h odot k/L; this fixes the positive sign in the unprimed vector. At beta2 its residue is +(h-g) odot (k-g)/L. The factors there are perpendicular, so the opposite relative sign is required. The absolute ratio s is the one from the cross-orthogonality equations in the preceding reduction. No normalization constants are needed for these eigenvector equations.

At either root alpha of p the unprimed and primed directions are of the form

    a_alpha g + b_alpha F_alpha,
    a_alpha g - b_alpha F_alpha,

where F_alpha=f+c_alpha(g-h-k), c_alpha=R(alpha)/(2q(alpha)), and a_alpha,b_alpha are both nonzero. The factors are perpendicular. Both c_alpha are different; neither is 1: otherwise the linear polynomial R-2(q-p) would vanish at alpha and beta2, forcing the excluded constant-choice pencil. Neither is 0 either, since R has its only root at beta0. These observations will ensure actual card simplicity later.

## 2. Reduce the exact coordinate operator to two integer parameters

The preceding card bounds give M+z<=12, M+w<=12 for M=a+b+c+x+y and active order N=M+w+z<=18. They and the integer arithmetic of section 1 leave 19 labeled positive size arrays. This bounds the active support by structural card arguments, not the graph order.

For fixed sizes, D is determined in the basis f,h,k,g by its Gram products. Put beta=beta0 and beta2=beta-L, and h'=h-g,k'=k-g. The eigenvector equations for A and A'=A+D from section 1 directly imply

    t1=D(h-r k), t2=D(h'+s k'),
    A h=beta h-t1/2,
    A k=beta k+t1/(2r),
    A h'=beta2 h'-t2/2,
    A k'=beta2 k'-t2/(2s),
    A g=A h-A h'=A k-A k'.

For example add the unprimed equation for h+r k to the primed equation for h-r k rewritten as an equation for A; subtract them for Ak. At beta2 the minus sign is instead in the unprimed vector, so the final t2 term has minus sign. An inconsistent pair of Ag expressions is impossible.

All four action vectors belong to K. In its signed column basis their coefficients are integers: there are pure f,h,k rows and a k+g row, so its coordinate left inverse is integral (after multiplying by the known row signs). Since A is integral, each action vector is integral, and the same is true for A'. In particular the f coefficient of Af, call it alpha, is an integer. At any pure f site it equals the signed quotient (Af)_v/f_v, which is in [-F/2,F/2-1] by the balanced f support and zero diagonal.

Given alpha and beta the other three coefficients of Af are uniquely determined by the three equations

    h·Af=f·Ah, k·Af=f·Ak, g·Af=f·Ag,

using symmetry of A. The coefficient matrix is the Gram matrix of h,k,g; it is positive definite because these columns are independent. Thus this is an exact rational linear solve of size three. Denote by C_A the four rows of coefficients of Af,Ah,Ak,Ag, which is the transpose of the usual matrix of A|K; keep only integer matrices satisfying full Gram symmetry. The coefficient matrix for A' is C_A plus the corresponding four rows of D's action.

The q eigenvectors vanish on the exterior and are genuine eigenvectors of the induced active adjacency (their exterior coordinate contributions to active products are zero). Every eigenvalue of an N-site simple adjacency has absolute value at most N-1 by the maximum absolute coordinate in an eigenvector. Thus the two integers beta and beta-L are in [-(N-1),N-1]. These finite ranges follow from the forced active support, not the total graph size.

At every nonempty row type v, each of the four signed columns c has support of even size n_c and half positive, half negative entries. The quotient of the row action (Ac)_i by its individual row sign lies between -n_c/2 and n_c/2-v_c: for v_c=1 the site's own positive contribution is excluded by the zero diagonal, and for v_c=0 no such exclusion occurs. This holds regardless of exterior degree and for either parent. Apply this bound to all four action rows of both C_A and C_A+C_D. Finally the two q roots are simple invisible eigenvalues, so rank(C_A-beta I)=rank(C_A-beta2 I)=3. There is no integer or spectrum approximation in these tests.

## 3. Signed-neighbor feasibility using only type counts

For each remaining size and coefficient tuple let P_j,M_j denote the respective positive and negative sign counts in row type j, with P_j+M_j=n_j. Enumerate all these counts subject to every column's balance (sum_j (P_j-M_j) v_j=0, where v_j is the unsigned row evaluation). The order of members within a sign class is irrelevant, so this is not an enumeration of graphs.

For a fixed site of type i and sign sigma which actually occurs, introduce t_j = number of its positive-sign neighbors in type j minus number of its negative-sign neighbors in that type. Let p_j,m_j be the respective available sign counts after excluding the site itself when j=i. Put d_j=sigma times the signed bilinear coefficient D(v_i,v_j), which is 0,1 or -1. The constraints A,A+D binary imply the necessary intervals

    d_j= 0:  -m_j <= t_j <= p_j,
    d_j= 1:  t_j=-m_j,
    d_j=-1:  t_j=p_j.

For d_j=1, a plus-sign neighbor is forbidden (the difference there is +1) and every minus-sign neighbor is forced (difference -1); the other cases follow similarly. The self-adjustment is correct because the type diagonal of D is zero. The exact coefficient action of A requires

    sum_j t_j v_j = sigma * C_A v_i,

where the right side has the four coordinate-action values at the site, and the v_i are column evaluation tuples. These constraints are necessary for every row, independent of symmetry between different rows; discarding a tuple with an infeasible single row is therefore sound. Keeping extra feasible tuples is harmless.

In the seven ordered types f,h,k,f+h,f+k,k+g,h+g, choose the three t values for f+h,f+k,k+g in their finite integer intervals. The g equation determines t_(h+g). The remaining three f,h,k equations then determine the pure-axis t values. Checking those intervals is exhaustive. We do not demand global graph construction, so no graph enumeration takes place.

## 4. Exact arithmetic certificate

The following complete, dependency-free JavaScript certificate implements sections 1–3. All rational linear algebra and rank predicates use exact BigInt fractions or integer row operations. Only small bounded integers are used for type counts, scalar inequalities and sign-neighbor intervals. The checked conversion from integer coordinates aborts for a magnitude above one million, so the subsequent four-term integer sums are exact in JavaScript's safe range. All candidates are processed, with no heuristic pruning.

```js

function certificate(){
  const types=[[1,0,0,0],[0,1,0,0],[0,0,1,0],[1,1,0,0],
               [1,0,1,0],[0,0,1,1],[0,1,0,1]];
  const sum=a=>a.reduce((x,y)=>x+y,0);
  const arrays=[];
  for(let a=1;a<=12;a++)for(let x=1;x<=12;x++)
  for(let y=1;y<=12;y++)for(let b=1;b<=12;b++)
  for(let c=1;c<=12;c++){
    const M=a+b+c+x+y;
    if(M>=12||x*c!==y*b)continue;
    for(let z=1;z<=12-M;z++)for(let w=1;w<=12-M;w++){
      const F=a+x+y,G=w+z,H=b+x+z,J=c+y+w;
      if([F,G,H,J].some(n=>n%2))continue;
      const B=b+x,C=c+y,m=B*C*w*z;
      let d=1;while(d*d<m)d++;
      if(d*d!==m)continue;
      const num=B*C*(w+z)+(B+C)*w*z;
      if(num%(2*d))continue;
      arrays.push({a,b,c,x,y,w,z,F,G,H,J,rn:B*z,rd:d,L:num/(2*d)});
    }
  }
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
  function Q(n,d=1){n=BigInt(n);d=BigInt(d);if(d===0n)throw Error("zero");
    if(d<0n){n=-n;d=-d}const k=gcd(n,d);return [n/k,d/k]}
  const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b));
  const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
  const vec=(...v)=>v.map(x=>Q(x)),scale=(v,s)=>v.map(x=>mul(x,s));
  const plus=(a,b)=>a.map((x,i)=>add(x,b[i]));
  const minus=(a,b)=>a.map((x,i)=>sub(x,b[i]));
  const dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),Q(0));
  const equal=(a,b)=>a.every((x,i)=>x[0]===b[i][0]&&x[1]===b[i][1]);
  const axes=[vec(1,0,0,0),vec(0,1,0,0),vec(0,0,1,0),vec(0,0,0,1)];
  function rank(A){
    A=A.map(r=>r.map(BigInt));let i=0;
    for(let j=0;j<4;j++){
      const k=A.findIndex((r,l)=>l>=i&&r[j]!==0n);
      if(k<0)continue;
      [A[i],A[k]]=[A[k],A[i]];
      for(let l=i+1;l<4;l++){
        const a=A[i][j],b=A[l][j];
        A[l]=A[l].map((v,k)=>a*v-b*A[i][k]);
      }
      i++;
    }
    return i;
  }
  function rowPossible(t,C,P){
    const n=[t.a,t.b,t.c,t.x,t.y,t.w,t.z];
    const M=n.map((v,i)=>v-P[i]);
    if([0,1,2,3].some(j=>sum(types.map((v,i)=>(P[i]-M[i])*v[j]))))return false;
    const D=types.map(v=>types.map(u=>v[0]*u[3]+v[3]*u[0]-v[1]*u[2]-v[2]*u[1]));
    for(let i=0;i<7;i++)for(const sig of [1,-1]){
      if((sig===1?P[i]:M[i])===0)continue;
      const lo=[],hi=[];
      for(let j=0;j<7;j++){
        const p=P[j]-(i===j&&sig===1?1:0),m=M[j]-(i===j&&sig===-1?1:0),d=sig*D[i][j];
        lo.push(d===-1?p:-m);hi.push(d===1?-m:p);
      }
      const target=C.map(v=>sig*sum(v.map((x,j)=>x*types[i][j])));
      let ok=false;
      for(let x=lo[3];x<=hi[3];x++)for(let y=lo[4];y<=hi[4];y++)
      for(let w=lo[5];w<=hi[5];w++){
        const z=target[3]-w;
        if(z<lo[6]||z>hi[6])continue;
        const p=target[0]-x-y,h=target[1]-x-z,k=target[2]-y-w;
        if(p>=lo[0]&&p<=hi[0]&&h>=lo[1]&&h<=hi[1]&&k>=lo[2]&&k<=hi[2])ok=true;
      }
      if(!ok)return false;
    }
    return true;
  }
  const stats=[0,0,0,0],survivors=[];
  for(const t of arrays){
    const {a,b,c,x,y,w,z,F,G,H,J,rn,rd,L}=t,N=a+b+c+x+y+w+z;
    const n=[a,b,c,x,y,w,z],r=Q(rn,rd),s=mul(r,Q(w,z));
    const gram=[[F,x,y,0],[x,H,0,z],[y,0,J,w],[0,z,w,G]];
    const Gr=gram.map(v=>vec(...v));
    const Dv=v=>{const a=Gr.map(row=>dot(row,v));return [a[3],neg(a[2]),neg(a[1]),a[0]]};
    const [fv,hv,kv,gv]=axes, hp=minus(hv,gv),kp=minus(kv,gv);
    const bounds=M=>types.every(v=>M.every((col,i)=>{
      const k=sum(col.map((x,j)=>x*v[j])),half=[F,H,J,G][i]/2;
      return k>=-half&&k<=half-v[i];
    }));
    for(let be=-(N-1);be<=N-1;be++){
      const be2=be-L;if(be2<-(N-1))continue;
      const t1=Dv(minus(hv,scale(kv,r))),t2=Dv(plus(hp,scale(kp,s)));
      const Ah=minus(scale(hv,Q(be)),scale(t1,Q(1,2)));
      const Ak=plus(scale(kv,Q(be)),scale(t1,div(Q(1,2),r)));
      const Ahp=minus(scale(hp,Q(be2)),scale(t2,Q(1,2)));
      const Akp=minus(scale(kp,Q(be2)),scale(t2,div(Q(1,2),s)));
      const Ag=minus(Ah,Ahp);
      if(!equal(Ag,minus(Ak,Akp))||[Ah,Ak,Ag].some(v=>v.some(x=>x[1]!==1n)))continue;
      for(let al=-F/2;al<=F/2-1;al++){
        const rhs=[Ah,Ak,Ag];
        const M=Gr.slice(1).map((row,i)=>row.slice(1).concat([
          sub(dot(Gr[0],rhs[i]),mul(row[0],Q(al)))]));
        for(let i=0;i<3;i++){
          const k=M.findIndex((row,j)=>j>=i&&row[i][0]!==0n);
          if(k<0)throw Error("singular");
          [M[i],M[k]]=[M[k],M[i]];
          const p=M[i][i];M[i]=M[i].map(x=>div(x,p));
          for(let j=0;j<3;j++)if(j!==i){
            const c=M[j][i];M[j]=M[j].map((x,k)=>sub(x,mul(c,M[i][k])));
          }
        }
        const A=[ [Q(al),...M.map(row=>row[3])],Ah,Ak,Ag ];
        if(A.some(v=>v.some(x=>x[1]!==1n)))continue;
        const C=A.map(v=>v.map(x=>{const n=Number(x[0]);if(!Number.isSafeInteger(n)||Math.abs(n)>1000000)throw Error("large");return n}));
        if(Gr.some((row,i)=>A.some((v,j)=>!equal([dot(row,v)],[dot(Gr[j],A[i])]))))continue;
        if(!bounds(C))continue;stats[0]++;
        const D=gram.map(row=>[row[3],-row[2],-row[1],row[0]]);
        const Cp=C.map((row,i)=>row.map((v,j)=>v+D[i][j]));
        if(!bounds(Cp))continue;stats[1]++;
        if([be,be2].some(b=>rank(C.map((row,i)=>row.map((v,j)=>v-(i===j?b:0))))!==3))continue;
        stats[2]++;
        let count=0;
        function visit(i,P){
          if(i===7){if(rowPossible(t,C,P)){count++;stats[3]++}return}
          for(let x=0;x<=n[i];x++)visit(i+1,P.concat(x))
        }
        visit(0,[]);
        if(count)survivors.push({sizes:n,be,be2,al,count});
      }
    }
  }
  return {arrays:arrays.length,stats,survivors};
}
console.log(JSON.stringify(certificate()));
```

Direct output:

```text
{"arrays":19,"stats":[51,23,11,16],"survivors":[{"sizes":[4,2,2,1,1,1,1],"be":2,"be2":-2,"al":-2,"count":8},{"sizes":[4,1,1,2,2,1,1],"be":1,"be2":-3,"al":2,"count":8}]}
```

The stats count coefficient tuples passing (in order) exact integer equations/Gram symmetry/A row bounds, both parents' row bounds, simple q-root ranks, and surviving sign-count assignments satisfying every local row condition. The two surviving size arrays, with coefficient parameters beta, beta2, alpha, are

    [4 2 1; 2 0 1; 1 1 0],   (2,-2,-2);
    [4 1 2; 1 0 1; 2 1 0],   (1,-3,2).

Both have G=2, H=J=4, r=s=1, L=4 and w=z=1. Neither is asserted to realize an adjacency or equal decks.

The calculation was crosschecked by a separate direct implementation that first solved all candidate coefficient actions with rational arithmetic, then applied integer rank filters and the sign-count feasibility in a separate pass, producing exactly the same 51,23,11,16 counts and two remaining tuples. The combined certificate was independently rerun in the same Dot session using BigInt throughout the rational solve. This is reproducible self-checking, not review by an independent mathematician.

## 5. Both sparse arrays contradict the three-retained-omission reciprocity lemma

For either remaining array the g support consists of two singleton mixed sites k+g and h+g with opposite signs, and H=J=4, g·h=g·k=1. Its sign reflection Q_g is literally their transposition; it preserves K and fixes K-perpendicular. We now show that it restores the entire p spectral component while leaving a rank-two q switch.

At a p eigenvalue the two directions are a g+b F_alpha and a g-b F_alpha with g perpendicular F_alpha. Reflection Q_g sends the primed vector to the negative of the unprimed vector. Thus their spectral projectors agree after this realignment at both p roots. For q0, q2 the old directions are h+k and h-k, while the primed ones are h-k and h+k-2g. Since Q_g fixes h-k and sends h+k-2g to h+k, the q spectral directions have been exactly exchanged between q0 and q2. Therefore A''=Q_g A' Q_g satisfies

    A''-A=-h odot k,
    E''-E=-(h odot k)/q

on all coordinates; the coefficient is precisely one because beta0-beta2=4 and ||h+k||²=||h-k||²=8. The full diagonal and ones responses agree between A and A'' by this resolvent difference. The old aligned matching is retained at all labels except the transposed two sites; we do not assume the matching at either of those sites.

Let X=supp(-k), Y=supp h, each a disjoint balanced four-site support. The h and k supports are perpendicular and each contains exactly one of the two transposed sites. Thus three matched omissions are retained on each. The only possible full walk response repetition is the original two-site g pair, across the supports, not within either one. Every changed support's four full responses are distinct.

The old card invisible spectrum is simple at the mixed f+h and f+k types, which are retained. Indeed in the original disjoint mixed-root case the q simple unprimed directions h±k have nonzero evaluation at both types, and the p directions a_alpha g+b_alpha F_alpha also do: g evaluates to zero and F_alpha evaluates to the nonzero signed value 1-c_alpha, as proved in section 1. Hence every full invisible eigenprojection there is nonzero and the apex zero-extension test gives simple invisible card eigenspaces.

After the transposition the p spectral plane is the orthogonal complement of span(h,k) in K (the two q directions span h,k). Reflection negating the h or k column fixes that p plane and conjugates the q switch, because their signed norms agree and directions h±k are exchanged. The opposite-column reflection fixes either of the named mixed omitted sites. Its movement rank is one, and the simple old card spectrum allows the skew bound two, so the actual old-to-new card permutation has a single four-cycle on the entire opposite changed support. As in [the shared-root proof](RANK-FOUR-SEVEN-GRID-SHARED-ROOT-EXCLUSION.md), sections 3–4, rank saturation forces opposite signs at opposite positions, and the local-degree matching establishes the adjacent degree band on both supports. For every retained omission, compression through unchanged sites then gives the same normalized four-cycle on the opposite support by the degree/sign rule.

All hypotheses of the three-retained-omission reciprocity argument proved there are now satisfied: common scalar switch factor 1/q, distinct responses within each support, common normalized cycles, and actual matched omissions on three sites of each support. Its quadratic interpolation identifies the full diagonal relations even for the omitted-label gaps. Then symmetry of the midpoint resolvent forces equality of the opposite-pair response sums on a four-cycle. Together with the balanced signed walk identity this forces a repeated response inside one four-site support, a contradiction.

Thus neither of the two sparse arrays can satisfy the ordinary deck. This completes the disjoint mixed-root exclusion, and hence the entire seven-type grid class 7f. In combination with the five previous seven-type arguments, every seven-projective-type signed discrepancy branch at full rank and corank four is handled.

## 6. Scope, audit and attribution

- Complement-and-exchange preserves D and the alignment; transforming the spectral argument preserves which q root has R=0 and flips the order of the two roots.
- The coordinate action constraints are necessary consequences of the rank-one projector eigenvectors, not a speculative choice of diagonal entries of A. The missing pure g row still allows an integral left inverse because k+g and k are present.
- The eigenvalue range is on the forced active block for eigenvectors supported there, not a restriction on the full graph. The type-sign row bound includes zero diagonal. The rank test uses the coordinate matrix or its transpose, whose ranks agree.
- The sign-count code solves each row's necessary four-component equations and forced binary-edge intervals, allowing independent feasible rows even if no symmetric adjacency realizes them. Therefore any true graph pair is included; eliminating all non-sparse tuples in this enlarged set is valid.
- All nontrivial mathematical structure precedes the finite check, and the final sparse exclusion handles arbitrary exterior and no omitted-card match at the swapped labels. The p evaluations at the two mixed apex types are nonzero by the degree-one polynomial argument, not an extra genericity condition.
- No numerical graph-order checks, no external solver, no formal proof or independent reviewer. General walk corank four and general Kelly–Ulam remain open: smaller signed cores and rank-two discrepancies are not covered by this result.

Signed classification credited to [Stanić, Theorem 4.3 and Figure 1](https://doi.org/10.26493/1855-3974.3666.43a). Earlier spectral-frame and card-cycle routes credited to [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained full proof inaccessible). Renewed direct primary-source/registry searches on Dec 29 found no exact previous theorem on the mixed seven-grid class or accepted general reconstruction resolution. Wang's [claimed general proof metadata](https://explore.openaire.eu/search/publication?pid=10.5281%2Fzenodo.19642359) is not a verified full argument here. No priority claim; retain on research pending consolidated independent review.
