# Seven grid types with two diagonal holes: scalar exclusion and spectral alternatives

29 December 2026. **Partial, not finished**, for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At full ordinary walk corank four and rank-four aligned adjacency difference, consider the final seven-type representative 7f, F6:0123567, retaining all cells of the signed 3-by-3 tensor grid except (2,2),(3,3). The scalar-pencil case is excluded. The nonscalar case reduces either to a three-eigenvalue pencil with only two forced active size arrays, or to a four-simple-eigenvalue mixed pencil with at most eighteen active sites and explicit integral spectral and size-ratio constraints. Arbitrary exterior is permitted. Neither remaining alternative is claimed impossible yet. Written self-audit, no independent review or priority assertion.

## 1. Coordinates and exact rational pencil

Use signed tensor coordinates from [the eight-grid pencil](RANK-FOUR-EIGHT-GRID-PENCIL.md), with the additional missing corner (2,2). The seven nonempty projective evaluations in f,h,k,g order are

    f, h, f+h, k, k+g, f+k, h+g.

Each is multiplied by the actual sign of its vertex, with exterior zero. They span four dimensions (the f,h,k axes and k+g suffice). The discrepancy is D=f odot g-h odot k, where odot denotes the symmetric dyad. Let

    [a b x; c 0 w; y z 0]

be positive type sizes at the present grid cells. Thus f,g and h,k respectively are perpendicular, with squared norms

    F=a+x+y, G=w+z, H=b+x+z, J=c+y+w,

all positive even since each signed column belongs to K. The cross products f·h=x, f·k=y, g·h=z, g·k=w are all positive.

For the diagonal-zero coordinate form of T=(zI-A')^(-1)-(zI-A)^(-1), here using z as spectral argument where unambiguous, the three pure axes and f+h,f+k force the first three diagonal entries and their fh,fk entries zero. The k+g and h+g evaluations impose the same relations H_kg=H_hg=-H_gg/2. Consequently the coefficient matrix is exactly

    C=[0 0 0 u; 0 0 v -s/2; 0 v 0 -s/2; u -s/2 -s/2 s].

The leading coefficients are u=z^-2+O(z^-3), v=-z^-2+O(z^-3), s=O(z^-3). Since its inverse is a matrix polynomial of degree at most two by the earlier coordinate resolvent inverse identity, the entries

    C^-1_14=1/u, C^-1_23=1/v,
    C^-1_12=C^-1_13=s/(2uv),
    C^-1_11=(s²/(2v)-s)/u²

give

    u=1/p, v=-1/q, s=R/(p q), deg R<=1,
    q divides R(2p+R).

Here p,q are monic quadratics each with two distinct real roots from the invisible spectrum. The inverse formulas follow by solving C times a vector equal to a prescribed vector: the first row determines coordinate 4, the middle two determine coordinates 3 and 2, and the last determines coordinate 1. In particular both leading principal exchange coefficients are nonzero rational functions; all coordinate poles are simple. Thus

    T=f odot g/p - h odot k/q
      + R/(2pq) * g odot (g-h-k).

The coefficient functions are rational over Q since A,A' have integral entries and Z has integral left inverse (extract the f,h,k rows and subtract k from k+g to extract g, with their signs). Therefore p,q have rational coefficients and, since their roots are eigenvalues of integral A or A', algebraic integers. Their coefficients are rational algebraic integers and hence integers. R is rational as well. At any common root of p,q, simple poles force R to vanish there. If p=q, the degree bound then gives R=0 and T=D/p.

## 2. Scalar pencil impossible

The only possible repeated full walk responses are the two sites of supp g when |supp g|=2. Indeed a nonzero vector in K with nonzero f coefficient has at least three nonzero types among the pure f,h,k evaluations and f+h,f+k: if both h,k coefficients are nonzero all three pure types are used; if just one is nonzero the other mixed evaluation is nonzero; if neither is nonzero both mixed evaluations are nonzero. If f coefficient is zero but h or k coefficient nonzero, then respectively h and f+h or k and f+k are nonzero, and either some further one of those four types is nonzero or one of k+g,h+g must be nonzero. Otherwise the vector is a multiple of g. This proves the claim via the criterion e_i-e_j in K.

Suppose T=D/p. Omit a site v of type k+g (cell (2,3)). Its nonzero changed support Y is exactly the four cells f,h,f+k,h+g; the signed discrepancy row is a copy of f-h. The only possible repeated response pair involves the two g-support cells k+g,h+g when each is singleton. The omitted vertex belongs to the former, and only the latter is in Y; so the changed slopes are distinct even in this sparse case.

The space of K vectors supported on Y is one-dimensional, spanned by f-h. Indeed vanishing at k forces its coefficient zero, at k+g forces g coefficient zero, and at f+h forces opposite f,h coefficients. With the common scalar resolvent factor, the paired-point compression through unchanged sites from [the nine-grid core proof](RANK-FOUR-NINE-TYPE-CORE.md) implies no compressed one/two-cycle, even cycles, and restriction of the omitted D-row to each compressed cycle belongs to K. Hence all Y sites are in one even compressed cycle. Its length is at least four.

The scalar-card double-conjugator bound [here](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2, says rank skew at most four; if equality holds then K_v lies in the skew range, and its support union contains every other type. If Y has at least six sites, its single even compressed cycle must occupy an actual six-cycle, exhausting the two nonreal pairs. But K_v also meets the two other surviving types k and f+h outside Y. This contradicts that six-site skew support. Therefore Y has exactly four sites, all four types singleton.

By transpose symmetry, an omitted h+g site similarly forces f,k,f+h,k+g to be singleton (equivalently use the row f-k and the parallel support-space argument). Together these force all seven types singleton. Then f has support a+x+y=3 and cannot have sum zero. Contradiction. This excludes the entire scalar branch, without using the invalid scalar-D² deduction.

## 3. Nonscalar classification by q-root residues

Suppose p!=q. At a p-only root alpha its rank-two residue is proportional to

    g odot (f+c_alpha (g-h-k)),
    c_alpha=R(alpha)/(2q(alpha)).

The factors are perpendicular because g·f=0 and g·(g-h-k)=G-z-w=0. At a q-only root beta, divisibility gives R(beta)=0 or R(beta)=-2p(beta). The residue is respectively proportional to

    h odot k   or   (h-g) odot (k-g),

with perpendicular factors in both cases (h-g)·(k-g)=0. Each residue has rank two. At a shared root both principal exchange entries occur with nonzero coefficients, so the residue has rank four (each coordinate matrix has determinant u²v²). This forces the exact invisible multiplicities (four simple for disjoint roots, or one double and two simple when shared).

If the q choices are both the first type, including a shared root where R must vanish, then R=0. If both q roots are of the second type, including a shared root where the condition also holds trivially, the polynomial R+2p has both q roots and leading 2, hence R=2(q-p). This case is equivalent to R=0 via the invertible relabeling of the tensor columns

    f'=-f-g+h+k, h'=h-g, k'=k-g, g'=-g.

Indeed on the seven evaluations the projective row map is f→f, h↔f+h, k↔f+k, k+g↔h+g with absorbed overall signs as appropriate. Direct dyad expansion gives D=f' odot g'-h' odot k' and the same pencil with R'=2(q-p)-R. No switching operation on the original adjacency is performed.

If R=0 and p,q are disjoint, the two simple p eigenvectors of A span f,g, since their rank-two residue ranges equal that plane. Similarly the q eigenvectors span h,k. The two planes would be perpendicular, contradicting f·h=x>0. Thus either:
- p,q share exactly one root and, after the preceding coordinate change if necessary, R=0; or
- p,q are disjoint and the q roots use the two different residue choices, with R nonzero.
There is no other nonscalar possibility. When a q root is shared it satisfies both alternatives, and the remaining q root decides which of the two constant-choice arguments applies.

## 4. Shared-root case: only two active size arrays remain

In the first alternative write p=(t-mu0)(t-mu1), q=(t-mu0)(t-mu2), where t is the spectral variable. The orthogonality and rank-two residue argument of [the eight-grid pencil](RANK-FOUR-EIGHT-GRID-PENCIL.md), section 3, uses only the four positive cross products x,y,z,w and perpendicularity within each pair. These hold here. Thus mu0 is doubled and extremal, mu1 and mu2 are simple on the same side of mu0. By exactly the rational characteristic/gap argument in [the eight-grid exclusion](RANK-FOUR-EIGHT-GRID-EXCLUSION.md), section 2, if R0=sqrt(x y z w) then

    R0 positive integer,
    L1=(F z w + G x y)/(2 R0),
    L2=(H y w + J x z)/(2 R0)

are positive, unequal integers equal to the two absolute spectral gaps. All derivations in that argument use the four positive side products and the raw column norms, which are given in section 1 with the missing corner size zero.

At either k+g or h+g omitted site both simple eigenprojections are nonzero (one coordinate from each exchange pair), as is the doubled-root projection by the invertible rank-four residue and equality of diagonal spectral weights. The card invisible spectrum is simple by the apex zero-extension test. The determinant correction on the unused line at the double root gives a proper conjugator fixing the omitted coordinate with movement rank two on K, hence every actual card permutation has skew rank at most four.

For a k+g omission the changed support of T is the union of f,h supports, the five cells f,h,f+h,f+k,h+g, since the rational coefficients differ and do not cancel identically. If responses repeat on the g pair, only h+g is changed, so distinctness on the changed support still holds. Symmetrically for h+g omission the changed union is f,k. Both changed sets are therefore contained in at most eight non-involutory sites. It follows that

    F+b+z<=8, F+c+w<=8.

Since F=a+x+y is even and >=4, F<=6. If F=6 then b=z=c=w=1, and parity of H,J forces x,y even. Positivity and a+x+y=6 then force x=y=2,a=2. This gives F6,G2,H=J4,R0=2 and L1=7/2, impossible.

For F=4, one of a,x,y equals two and the others one. If a=2,x=y=1, parity forces b+z and c+w odd and at most four, hence both three. G even forces z,w to have the same parity, so (z,w)=(1,1) or (2,2). Both resulting arrays satisfy the remaining arithmetic. Otherwise transpose if necessary to take a=1,x=2,y=1. Then b+z is even, at most four; c+w=3. If w=1 then z=1 or3 by G even, making x y z w equal 2 or6, not square. If w=2 then z=2 by the even parity and b>=1 bound, making product 8, not square. This excludes the case.

The two surviving arrays, in the transformed R=0 coordinates if applicable, are exactly

    [2 2 1; 2 0 1; 1 1 0],   gaps (3,4), active size 10,
    [2 1 1; 1 0 2; 1 2 0],   gaps (5,4), active size 10.

The g support may indeed have two repeated-response sites in the first case. The arbitrary exterior remains unbounded. This is a forced structural reduction, not a graph-order computation.

## 5. Disjoint mixed-root case: exact ratio and arithmetic constraints

Let the q roots beta0,beta2 use respectively R=0 and R=-2p there. Since R is a nonzero rational linear polynomial, beta0 is rational and hence integer; the monic integer q then gives beta2 integer.

Write B=b+x and C=c+y, positive. The two p-only residue vectors involve F_i=f+c_i(g-h-k), for the distinct roots alpha1,alpha2 of p. We have

    F_i·h=x-c_i B, F_i·k=y-c_i C.

The numbers c1,c2 are different: equality c would imply R=2c(q-p) by its two p-root values and degree at most one, incompatible with the different q-root choices.

Write the unprimed/primed simple eigenvectors at each p root as a_i g ± b_i F_i, and at beta0 as u h ± v k, with all coefficients nonzero. Their pairwise orthogonality (separately in A and A') gives

    a_i u z + b_i v (y-c_i C)=0,
    a_i v w + b_i u (x-c_i B)=0.

All terms outside the parentheses are nonzero; hence neither parenthesis vanishes. Dividing shows that (y-c_i C)/(x-c_i B) is the same for both i. Since c1!=c2, cross-multiplication forces

    x C=y B, equivalently x c=y b.

At beta2 use eigenvector generators u' (h-g) ± v' (k-g). Orthogonality to the beta0 vectors in both graphs adds and subtracts to give

    u u' B + v v' C=0,
    u v' z + v u' w=0.

Consequently (v/u)^2=B z/(C w). The simple beta0 residue of -h odot k/q equates -2uv to -1/(beta0-beta2) with the normalized eigenvectors. Since h and k are perpendicular, the two unit-norm coefficients yield

    |beta0-beta2| = ((B+z)/r + (C+w)r)/2,
    r=sqrt(B z/(C w)),

or equivalently

    |beta0-beta2| =
      [B C (w+z) + (B+C) w z] / [2 sqrt(B C w z)].

The left side is an integer, the numerator strictly positive integral, hence B C w z is a perfect square. These constraints are necessary, not sufficient. The disjoint mixed-root case still needs card constraints and exclusion/reconstruction.

## 6. Disjoint mixed-root case also has at most eighteen active sites

At a k+g site the evaluation of g is its sign, and that of each F_i is zero; the simple p eigenlines therefore have nonzero evaluation from their g component. The beta0 eigenline has nonzero k component there, and the beta2 eigenline has nonzero h-g component there. At h+g the analogous evaluations use g, h, and k-g. Thus all four simple full invisible eigenprojections are nonzero at either chosen apex. Their equal diagonal weights allow a unique sign-corrected orthogonal conjugator on K fixing the projected omitted coordinate, extended by identity on K-perpendicular. The invisible card eigenspaces are simple by the zero-extension test. We only need rank(Q-I)<=3, since it fixes one nonzero vector on the four-dimensional K, and accordingly rank skew(U)<=6 for every actual matched card permutation. No proper determinant is assumed in this branch.

At k+g the T row, after removing the apex sign, equals

    f/p - h/q + R/(2pq) (g-h-k).

Its coefficients on the six other projective row types are all nonzero rational functions. In common denominator pq their numerators on f,h,f+h,k,f+k,h+g are respectively q, -p-R/2, q-p-R/2, -R/2, q-R/2, -p. The only potential additional cancellation, q-p-R/2 identically zero, would be the constant-choice pencil R=2(q-p), excluded here. The coefficient on its own k+g type is zero. By transpose the same holds for h+g. Repeated response slopes, if present, only lie on the g pair, and one of those is omitted in the chosen deletion, so the other six types' changed slopes are distinct. They must all lie in non-involutory cycles. Three nonreal eigenvalue pairs accommodate at most twelve such sites. Consequently with M=a+b+c+x+y we have

    M+z<=12, M+w<=12.

Since M>=6 (F even >=4 and b,c positive), the active order N=M+w+z is at most 24-M<=18. This bound does not constrain exterior order.

The arithmetic of section 5 and these two inequalities leave exactly 19 labeled size arrays. The following exact finite integer calculation enumerates only these forced size variables, not graphs or parent orders. The last test is divisibility of the positive integer numerator by twice the integer square root, equivalent to the integer gap condition.

```js
const rows=[];
for(let a=1;a<=12;a++)for(let x=1;x<=12;x++)
for(let y=1;y<=12;y++)for(let b=1;b<=12;b++)
for(let c=1;c<=12;c++){
  const M=a+x+y+b+c;
  if(M>=12||x*c!==y*b)continue;
  for(let z=1;z<=12-M;z++)for(let w=1;w<=12-M;w++){
    if([a+x+y,w+z,b+x+z,c+y+w].some(n=>n%2))continue;
    const B=b+x,C=c+y,m=B*C*w*z;
    let r=1;while(r*r<m)r++;
    if(r*r!==m)continue;
    const num=B*C*(w+z)+(B+C)*w*z;
    if(num%(2*r))continue;
    rows.push([a,b,c,x,y,w,z,num/(2*r)]);
  }
}
console.log(rows.length,rows);
```

The direct run gives 19, with active orders between 10 and 18 inclusive. These are candidates satisfying the necessary arithmetic and general card-size bound, not examples of equal decks. Neither disjoint nor shared-root branch is closed.

## 7. Scope, audit, attribution

The seven-type tensor core is the remaining class 7f in [the structural ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md), up to swapping the parent graphs and signed core equivalence. All basis changes are on signed columns only, not on the binary adjacency. The inverse identity is over rational functions with full coordinate rank. Simple and shared-root residue ranks follow from the explicit form, not speculative eigenvalue labels. The scalar proof requires distinct changed slopes only, so includes the possible repeated g support. All nonscalar cardinality inequalities are from actual matched cards, with the proper conjugator and simple invisible card spectrum checked at the chosen shared-root omissions; the repeated pair is not both changed there. The two remaining size arrays follow from parity, two card bounds and exact gap arithmetic. The disjoint case ratio uses both distinct p roots and both different q residue choices. No claim about closure of either nonscalar branch.

Classification credited to [Stanić, Theorem 4.3/Fig. 1](https://doi.org/10.26493/1855-3974.3666.43a); earlier low-corank approach credited to [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/), full retained proof inaccessible. Fresh primary-source/registry searches Dec 29 found no accepted general resolution or exact earlier 7f theorem; Farrugia's [walk-matrix-only result](https://arxiv.org/abs/2612.33579) has different scope. Wang's [indexed general proof claim](https://explore.openaire.eu/search/publication?pid=10.5281%2Fzenodo.19642359) remains inaccessible in full and unassessed. Priority uncertain. No independent review/formal verification. Keep on research.
