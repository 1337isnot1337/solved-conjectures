# Constant adjacency constraints from coupled paired cycles

**28 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Builds on [CORANK-THREE-COUPLED-FINITE-CORE.md](CORANK-THREE-COUPLED-FINITE-CORE.md). These are exact structural restrictions on the coupled distinct-response branch and arbitrary surrounding vertices, not a general reconstruction proof. Self-audited; no independent review or formal verification.

## 1. Every compressed cycle yields a real constant invisible vector

Use the setup from the preceding coupled notes: K=span(p,w,q), with p,q balanced signed factors on disjoint pieces, p perpendicular to w, and ||p||=||w||. Let X_*=supp(p) union supp(w), Y=supp(q); they are disjoint. The restriction of A obeys

```math
A p=a p+c w-\tfrac12||p||^2q,
\qquad A w=c p+d w,
\qquad c\ne0.
```

The resolvent difference is T=fq^T+qf^T, where f=kappa[(z-d)p+c w], kappa nonzero. Let B=1^T(zI-A)^(-1), with full response columns lambda_i. For an actual reverse card isomorphism omitting a site in Y, let C be any compressed paired-point matching cycle on X_*. Denote the restrictions of p,w to C, with zeros elsewhere, by p_C,w_C.

The earlier line-intersection identities and the equality of old/new paired points around each cycle give

```math
\sum_{i\in C}f_i=0,
\qquad \sum_{i\in C}f_i\lambda_i=0.
```

For completeness, the paired points have r_i=s_i-t_i and second coordinate W_i=a_i/a_v+s_i²-2s_it_i when omitting v. The primed difference of t_i is a nonzero scalar times f_i for fixed omitted v in Y. Summing each coordinate difference around a matching cycle gives the two equations, since the slope parameter s_i is lambda_i/lambda_v. From the first and the explicit linear polynomial vector f/kappa,

```math
\mathbf1^Tp_C=\mathbf1^Tw_C=0.
```

The second then implies a *constant* ordinary invisible relation:

```math
h_C=(A-dI)p_C+c w_C\in K.
```

Indeed B A=z B-1^T, so B h_C=((z-d)B p_C+c B w_C)-1^T p_C=0. No inference that p_C or w_C separately belongs to K is needed. This is important for a field-valued switched direction.

Write its unique decomposition

```math
h_C=\alpha_C p+\beta_C w-\tfrac12||p_C||^2q.
```

The q coefficient follows because at any i in Y, the binary cross entries at signed sites j in X are (1-p_j q_i)/2. Thus (A p_C)_i=-(||p_C||²/2)q_i by balance. The other two coefficients follow by taking p,w inner products, using the displayed A p,A w identities and ||w||=||p||:

```math
\alpha_C=\frac{(a-d)||p_C||^2+2c\langle p_C,w_C\rangle}{||p||^2},
\qquad
\beta_C=\frac{c(||p_C||^2+||w_C||^2)}{||p||^2}.
```

In particular beta_C is nonzero for every nonempty compressed cycle (p_C,w_C cannot both vanish because every active site is in X_*), and beta_C/c is positive. The sum of all beta_C for any fixed matching is 2c, since its cycles partition X_* and the two squared norms agree. In particular **the signed p_C neighbor sum vanishes at every vertex outside X_* union Y**, since the full K is supported there and p_C,w_C also are zero there. If a cycle contains exactly two signed p sites, they have opposite signs and identical adjacency to every exterior vertex. This last conclusion constrains arbitrary collar size, not just the finite active core.

## 2. A two-three-cycle reverse deletion forces an exact coupled coefficient

Suppose |X_*|=6 and a reverse deletion uses two three-cycles C,D as in the finite-core theorem. Each triple contains two signed p sites (one of each sign), and a single site of Z=X_* minus supp(p). Denote their latter sites z_C,z_D. Their w coordinates are opposite nonzero numbers because Z has two sites and is balanced. Write |w_{z_C}|=|w_{z_D}|=m>0; ||p||²=||w||²=4.

At z_D, the constant relation in section 1 for C gives (A p_C)_{z_D}=beta_C w_{z_D}. Because p_C is a two-site signed vector, this adjacency expression is an integer in {-1,0,1}; it is nonzero by beta_C and w_{z_D} nonzero. Thus |beta_C|m=1. Similarly |beta_D|m=1. Both beta coefficients have the sign of c, so beta_C=beta_D. Their sum is 2c, hence

```math
\beta_C=\beta_D=c,\qquad |c w_{z_C}|=|c w_{z_D}|=1,
\qquad ||w_C||^2=||w_D||^2=2.
```

At z_C the same relation gives (A p_C)_{z_C}=(beta_C-c)w_{z_C}=0; the r-only site has equal adjacency to the two p sites in its own triple. At the opposite r-only site, it differs in adjacency to those two p sites, since the difference is +/-1. Reverse the roles for D. The restrictions additionally force each triple's two p sites to share their adjacency at all vertices exterior to the ten-site core by section 1.

Let epsilon_C in {0,1} record the edge between the two signed p sites within C, and epsilon_D the analogous edge on D. Their p coordinates are opposite, so the restriction of A p_C at these two p sites is -epsilon_C p_C. But beta_C=c in the constant relation means the w contribution cancels on C and A p_C at these sites equals (d+alpha_C)p_C. Thus alpha_C=-d-epsilon_C and similarly alpha_D=-d-epsilon_D. Also alpha_C+alpha_D=a-d by summing the two formulas (the inner products sum to p perpendicular to w). Hence

```math
d=-a-\epsilon_C-\epsilon_D.
```

Let u be the positive p site of C and v its negative one. The difference of alpha formulas gives

```math
c(w_u-w_v)=\alpha_C-\alpha_D=\epsilon_D-\epsilon_C .
```

Cycle balance of w gives c(w_u+w_v)=-c w_{z_C}, which is +/-1. The pair of equations determines these two c w coordinates exactly:

```math
c w_u=\frac{-c w_{z_C}+\epsilon_D-\epsilon_C}{2},
\qquad
c w_v=\frac{-c w_{z_C}-\epsilon_D+\epsilon_C}{2}.
```

The corresponding pair on D interchanges C,D, with c w_{z_D}=-c w_{z_C}. There are two forms, up to the sign of w and interchange of triples:
- If epsilon_C=epsilon_D, the two c w entries on each triple's p sites are equal, each of magnitude 1/2, with the signs reversed between triples. The r-only entries are +/-1. The squared norm of c w is 3, so c²=3/4.
- If epsilon_C differs from epsilon_D, each triple's two p sites have c w entries 0 and +/-1 (the nonzero one has the sign opposite to the r-only entry). The r-only entries are +/-1. The squared norm of c w is 4, so c²=1.

This exact dichotomy applies if even one reverse deletion has two three-cycles. It replaces a continuous two-dimensional spectator direction by explicit rational coordinate patterns for c w and fixes c², independently of total graph order. A reverse deletion with a single six-cycle is not claimed to obey this dichotomy. It remains to compare all four Y deletions and the opposite X_* deletions, and prove their compatibility impossible or obtain a graph isomorphism.

## Prior art and self-audit

The [ProofAtlas earlier working record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) includes the one-sided coupled finite-core task, repeated-spectrum permutation bounds and unresolved collar analysis. Its full retained equations are inaccessible; the degree of overlap of these explicit coefficient identities is uncertain. The current note credits that route and the previously checked cyclic splitting. Related walk-matrix papers [Zhu–Yue](https://arxiv.org/abs/2609.36895) and [Farrugia](https://arxiv.org/abs/2612.33579) concern corank two. No accepted general resolution was found in the bounded current review; no priority claim.

Audit: cycle-wise balances are of the actual field-valued difference f and weighted f; multiplying the polynomial factor out gives two constant zero-sum equations, while B A=z B-1^T gives a constant invisible vector only in the stated combination. Projection onto q follows from exact signed binary cross edges, not from an unproved invariance of the restricted factors. The alpha and beta formulas use the symmetric A action on p,w and the equal norms; beta_C/c>0 for a nonempty cycle. The exterior neighbor-sum restriction follows by coordinate support. In the two-three-cycle case each has exactly two p sites by balanced signs and total four, and exactly one r-only site by all six active. The integer bound on A p_C at the opposite r-only site is one because the signs are opposite. Both nonzero beta coefficients have the same sign, so the magnitudes enforce equality, then beta_C=c by their sum. Within a triple the two-site adjacency action is precisely -epsilon_C p_C; the w term cancels there, giving the d and alpha identities. Their difference and w sum determine each entry and the two squared norms; there is no estimate or numerical search involved. General reconstruction remains unresolved and this work stays on research.
