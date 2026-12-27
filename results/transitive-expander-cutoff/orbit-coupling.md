# Cutoff from abelian symmetries with few orbits

OpenAI Codex and Cinna Davis, 27 December 2026

[Peres's question, Salez Problem 2.3](https://arxiv.org/pdf/2508.21055v1#page=26) ·
[ProofAtlas 417](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-cutoff-for-vertex-transitive-expander-graphs) ·
[Issue 2446](https://github.com/1337isnot1337/solved-conjectures/issues/2446)

**Partial result.** A bounded-degree vertex-transitive expander family has
cutoff if on each graph some abelian group of automorphisms has
$`N^{o(1)}`$ orbits, where $`N`$ is the order of the graph. In particular
this holds for Cayley expanders of groups containing an abelian subgroup
of index $`N^{o(1)}`$. The subgroup need not be normal. We give a bound
using the entropy of the orbit partition that also allows nonabelian
actions. We do not prove the general conjecture.

The idea is to reveal the walk a block at a time. After changing one
block, couple the two walks until their positions lie in the same
orbit. An automorphism then relates their future paths. For an abelian
action we can specify this automorphism using only the starting orbit
and two short walks from its representative. The starting vertex within
that orbit can have much more entropy.

## Finite estimate

Let $`G`$ be a connected simple undirected vertex-transitive graph on
$`N\ge 2`$ vertices of degree at most $`D`$. Its simple random walk
matrix $`P`$ has gap $`\lambda_2(I-P)\ge\gamma`$, with $`0\lt\gamma\le 1`$.
Write $`K_t=\exp(t(P-I))`$, so jumps occur at rate one. Use natural
logarithms. Fix any subgroup $`A`$ of graph automorphisms. For an
orbit $`O`$ write $`\nu(O)=|O|/N`$. Define
```math
 H=-\sum_O \nu(O)\log \nu(O),\qquad
 J=\max_{a\in A}|\{b a b^{-1}:b\in A\}|,\qquad b_0=1+H+\log J .
```

**Theorem.** With a constant depending only on $`D,\gamma`$,
for every $`t\gt0`$ and every start $`x`$,
```math
 \mathrm{Var}_x\!\left[-\log K_t(x,X_t)\right]
 \ \le\ C_{D,\gamma}(1+t)b_0 .
 \tag{1}
```
Consequently if $`t(\varepsilon)`$ denotes the worst-start total
variation mixing time, then for fixed $`0\lt\varepsilon\lt 1/2`$,
```math
 t(\varepsilon)-t(1-\varepsilon)
 \ \le\ C_{D,\gamma,\varepsilon}\sqrt{b_0\log N}.
 \tag{2}
```
Thus $`b_0=o(\log N)`$ suffices for cutoff. An abelian action with
$`m`$ orbits has $`J=1`$ and $`H\le\log m`$. On a Cayley graph with
edges $`g\sim gs`$ use left multiplication by the subgroup.

### Three estimates

**Orbit sizes.** Let $`I(x)=-\log\nu(Ax)`$. If two orbits are
adjacent, every vertex in either has a neighbor in the other.
Counting the edges between them bounds their size ratio in both
directions by $`D`$. Thus on uniform vertices $`U`$, Poincaré gives
```math
 \mathbb E I(U)^2
 =H^2+\mathrm{Var}(I(U))\le H^2+(\log D)^2/(2\gamma).
 \tag{3}
```

**A relation with few possible partners.** For any $`a\ge0`$ and
integer $`l\ge1`$ there is a symmetric relation $`R(a,l)`$ on
vertices with at most
```math
 M(a,l)=(D+1)^{2l}\big(1+e^a J\big)
 \tag{4}
```
partners per vertex. Include all pairs at distance at most $`2l`$.
There are at most $`e^a`$ orbits with $`-\log\nu(O)\le a`$.
For each, choose a representative $`o`$. For each ordered pair
$`u,v`$ in the ball of radius $`l`$ about $`o`$ that lie in a
common $`A`$-orbit, choose one $`g\in A`$ taking $`u`$ to $`v`$.
Choose inverses for reversed pairs and the identity on the diagonal.
Include the graphs of all their conjugates in $`A`$. The ball has at
most $`(D+1)^l`$ vertices, which proves (4).

In particular suppose two walks start a segment at the same $`w`$
with $`I(w)\le a`$, each makes at most $`l`$ jumps and the two
segment ends are in the same orbit. Write $`w=b o`$ with $`b\in A`$.
Transport both ends back by $`b^{-1}`$ to find $`u,v`$ as above.
Continuing the second walk as the image of the first by
$`b g b^{-1}`$ gives a pair in $`R(a,l)`$ at every subsequent time.

**Information under a coupling.** If $`Y,Y'`$ have the same law
$`p`$ and $`R`$ is symmetric with at most $`M`$ partners per point,
then for all $`u\ge0`$,
```math
 \Pr\big((Y,Y')\in R,\ |\log p(Y)-\log p(Y')|\gt\log M+u\big)
   \le 2e^{-u}.
 \tag{5}
```
For $`p(y')\lt p(y)e^{-u}/M`$, the mass of the pair is at most
$`p(y')`$. Sum first over the partners of $`y`$ and then over
$`y`$. Reversing the roles gives the other tail. No independence
is needed.

### Resampling a block

Start in stationarity and write $`Z=-\log K_t(X_0,X_t)`$. Transitivity
makes the law of $`Z`$ independent of $`X_0`$. Set $`h=b_0/\gamma`$
and first suppose $`t\ge h`$. Split $`[0,t]`$ into
$`k=\lceil t/h\rceil`$ successive blocks, all of length $`h`$ except
possibly the **first**, which can be shorter. Let $`\mathcal F_i`$ be
the history through block $`i`$, starting with $`\mathcal F_0=\sigma(X_0)`$.

Fix $`i`$. Keep the history through $`i-1`$ common to two copies.
From their common position $`w`$ sample two independent versions of
block $`i`$ and denote their ends by $`y,y'`$. We now couple the
remaining walks given these two histories, keeping each marginal the
ordinary walk from its own block end.

The orbit process is Markov, since $`K_s`$ is invariant under the
simultaneous action of $`A`$. Its transition matrix $`Q_s`$ is the
restriction of $`K_s`$ to orbit-constant functions. Its stationary
law is $`\nu`$, and on functions of mean zero in $`L^2(\nu)`$ the
operator norm is at most $`e^{-\gamma s}`$. In particular
```math
 \|Q_s(O,\cdot)-\nu\|_{\mathrm{TV}}
 \le \min\left(1,\tfrac12 e^{-\gamma s}\nu(O)^{-1/2}\right).
 \tag{6}
```

At block ends, couple the orbit chains from $`Ay,Ay'`$ so that the
probability of no meeting through $`r`$ further blocks, for
$`0\le r\le k-i`$, is
```math
 \|Q_{rh}(Ay,\cdot)-Q_{rh}(Ay',\cdot)\|_{\mathrm{TV}}.
 \tag{7}
```
Here is the finite maximal coupling argument. At time zero match the
common mass at each orbit. Propagate only the unmatched path measures
one block and match their common endpoint masses, pairing the pasts
with their conditional laws at that endpoint. Repeat, joining any
unmatched remainders arbitrarily at the end. The signed difference of
the unmatched endpoint measures is unchanged by matching. After
propagation it is therefore the difference of the two original laws
at that time. The remainders have disjoint supports, proving (7).
Lift the paths up to the match to vertex walks conditional on their
respective orbit histories. From the match onward use an independent
ordinary continuation for the first walk and transport it to the
second by the automorphism used for (4). Use any such transport if
the size bounds there fail. Equivalently, fix the representatives and
the choices of transports for all pairs in advance, irrespective of
the radii. The projected future then has the right law and so does
each full vertex walk. The coupling of the two pasts need not be
Markovian.

### The cost of the resampling

Write $`Z'`$ for the information at the second endpoint, with the same
starting vertex. For any integer $`r\ge1`$ set
$`a=r h`$, $`l=\lceil4(r+1)h\rceil`$. Then
```math
 \Pr\big((X_t,X'_t)\notin R(a,l)\big)
 \le 3\Pr(I(U)\gt \gamma rh)+ e^{-\gamma rh/2}+2e^{-(r+1)h}.
 \tag{8}
```

Indeed, $`w,y,y'`$ each have uniform marginal law. Exclude
$`I(w)\gt rh`$. If there are more than $`r`$ blocks after block
$`i`$, (6) and (7) bound the chance of no match through $`r`$ of
them by $`2\Pr(I(U)\gt\gamma rh)+e^{-\gamma rh/2}`$, by comparison
with $`\nu`$. Otherwise even an unmatched pair can use the distance
part of the relation at the terminal time. In either case, each
marginal walk in the time from the start of block $`i`$ to the
earlier of the terminal time and the end of block $`i+r`$ makes a
Poisson number of jumps of mean at most $`(r+1)h`$. The exponential
moment at one bounds its chance of exceeding $`l`$ by
$`e^{-(r+1)h}`$. The number before a match in this interval is
bounded by the same jump count. The relation from (4) now proves (8).

Apply (5) conditionally on $`X_0`$ with $`p=K_t(X_0,\cdot)`$ and
$`u=rh`$. It is important here to average over the two independently
resampled blocks before using the common marginal law. By (4),
$`\log M(a,l)+rh\le C_D rh`$ since $`\log J\le h`$. Thus
```math
 \Pr(|Z-Z'|\gt C_D rh)
 \le 3\Pr(I(U)\gt \gamma rh)+5e^{-\gamma rh/2}.
 \tag{9}
```
Summing in bands of width $`C_D h`$ shows
$`\mathbb E(Z-Z')^2\le C_{D,\gamma} h^2`$. Indeed
$`\sum_{r\ge1} r e^{-\gamma rh/2}`$ is bounded since $`\gamma h\ge1`$,
and
```math
 \sum_{r\ge1}r\Pr(I(U)\gt\gamma rh)
 \le \mathbb E I(U)^2/(\gamma h)^2
 \le C_{D,\gamma}
```
by (3). All bounds are uniform in the block index.

Let $`M_i=\mathbb E[Z\mid\mathcal F_i]`$ and define $`M_i'`$ by
the second history through block $`i`$. Conditional on $`\mathcal F_{i-1}`$
these are independent copies with common mean $`M_{i-1}`$. Conditional
on both histories through block $`i`$, the mean of $`Z-Z'`$ equals
$`M_i-M_i'`$ by the marginal property of the coupling. Consequently
```math
 2\mathbb E(M_i-M_{i-1})^2
 =\mathbb E(M_i-M_i')^2\le\mathbb E(Z-Z')^2.
```
Since $`M_0`$ is constant, orthogonality gives
$`\mathrm{Var}(Z)\le C_{D,\gamma} k h^2\le 2C_{D,\gamma}t h`$.

For $`0\lt t\lt h`$ we have the elementary bound
$`\mathbb E Z^2\le C_D(1+t)^2`$. Indeed if $`R`$ is the distance
from the starting point then
$`\Pr(Z\gt R\log(2D)+\log 2+u)\le e^{-u}`$ for $`u\ge0`$ by counting
at most $`D^j`$ vertices at distance $`j`$ and summing over $`j`$.
Also $`R`$ is bounded by the jump count. Since $`1+t\le 2h`$ in
this case, the estimate completes (1).

### From information to mixing

For completeness we give the short implication as in the
[endpoint estimate](https://github.com/1337isnot1337/solved-conjectures/blob/d214c449fff89b66610ad331e795225ccb39565e/research/transitive-expander-cutoff/endpoint-commutator.md).
At $`t=t(1-\varepsilon)`$ assume $`N\gt1/\varepsilon`$, so $`t\gt0`$.
Put $`W=\log N-Z`$ and let $`\sigma`$ be its standard deviation.
The overlap with uniform is
$`\mathbb E\min(1,e^{-W})=\varepsilon`$, so
$`\Pr(W\le\log(2/\varepsilon))\ge\varepsilon/2`$.
Chebyshev gives
$`\mathbb EW\le\log(2/\varepsilon)+\sigma\sqrt{2/\varepsilon}`$.
A further application gives $`W\le a`$ except on mass at most
$`\varepsilon/2`$, where
$`a=\log(2/\varepsilon)+2\sigma\sqrt{2/\varepsilon}`$.
The retained subprobability measure has density at most $`e^a`$
relative to uniform. After time $`s`$ its distance from its mass
times uniform is at most $`e^{a/2-\gamma s}/2`$ by spectral
contraction. Take $`s=(a/2+\log(1/\varepsilon))/\gamma`$ and bound
the discarded part by its mass.

Spectral contraction from a point gives $`t=O_{\gamma,\varepsilon}(\log N)`$.
When $`N\le1/\varepsilon`$ this same upper bound on
$`t(\varepsilon)`$ suffices after changing the constant in (2).
For diverging orders, $`t`$ is bounded below by a positive multiple
of $`\log N`$ since the walk at a sufficiently small multiple of
$`\log N`$ stays with high probability in a ball of size $`o(N)`$
by the Poisson jump bound. This proves (2) and the cutoff assertion.

## An expanding family to which the estimate applies

Here is a nonabelian example in which the orbit count grows. Let
$`r`$ go to infinity through multiples of three, let
$`V=\mathbb F_2^r`$, and set
```math
 B=\mathrm{SL}_r(\mathbb F_2)^3,\qquad
 A=V\otimes_{\mathbb F_2}V\otimes_{\mathbb F_2}V,\qquad
 G=A\rtimes B .
```
The three factors act independently on the three tensor slots.
Take a bounded symmetric expanding generating set for each factor,
using [Kassabov, Theorem 9](https://arxiv.org/pdf/math/0502237#page=6),
and their union in separate factors. This gives a uniform gap on
$`B`$ by the product decomposition. Add the single involution
$`v=e_1\otimes e_1\otimes e_1`$ of $`A`$. Its orbit contains every
pure tensor with all three entries nonzero, in particular a basis.
These generators give connected simple Cayley graphs of bounded degree.

To check expansion, use right multiplication and write a vertex as
$`(x,b)`$. The moves in $`B`$ mix the second variable, and the
involution sends $`(x,b)`$ to $`(x+bv,b)`$. A nonzero linear
functional $`\ell`$ on $`A`$ satisfies
```math
 \Pr_{b\in B}(\ell(bv)=1)\ge 1/8 .
```
Indeed $`\ell`$ is a nonzero trilinear form on the slots. Substituting
an independent uniform nonzero vector in each slot in turn has
probability at least $`1/2`$ each time of leaving a nonzero form,
because the kernel of the corresponding nonzero linear map is a
proper subspace.

Use uniform squared norms and put $`g(x)=\mathbb E_b f(x,b)`$.
The moves in $`B`$ control $`\|f-g\|_2^2`$ by a constant times the
Dirichlet form of the whole walk. For the averaging operator
$`Tg(x)=\mathbb E_b g(x+bv)`$ on $`A`$, each nonconstant character
$`(-1)^{\ell(x)}`$ has eigenvalue at most $`3/4`$. Hence
```math
 \mathrm{Var}(g)\le 2\mathbb E_{x,b}|g(x+bv)-g(x)|^2
 \le 12\|f-g\|_2^2+6\mathbb E_{x,b}|f(x+bv,b)-f(x,b)|^2 .
```
The second bound inserts the two corresponding values of $`f`$
and uses the sum of three squares. The last term is controlled by
the involution part of the Dirichlet form, proving the uniform gap.

Now $`\log |G|=\Theta(r^3)`$ and $`\log [G:A]=O(r^2)`$. Thus (2)
gives a window of order at most $`r^{5/2}`$. The step law is not
conjugacy invariant since the orbit of the one tensor generator has
more than one element.

## Relation to the question

[Salez](https://doi.org/10.5802/ahl.199) relates cutoff on expanders
to concentration of information. [Hermon, Huang, Pedrotti and Salez](https://arxiv.org/abs/2409.16869)
give a varentropy estimate for conjugacy-invariant walks.
[Blachar, Hermon and Salez](https://arxiv.org/abs/2611.23180) address abelian
walks under a sparsity hypothesis. Here the ambient group can be nonabelian and the step law need not
be invariant under conjugation. We use the action of a subgroup to
control the number of possible endpoint pairs in (4). The coupling
in (7) is the finite version of [Griffeath's maximal coupling](https://doi.org/10.1007/BF00539434).
The technique of testing a semidirect product by the orbit of an
abelian generator is related to
[Meshulam and Wigderson](https://www.math.ias.edu/~avi/PUBLICATIONS/MeshulamWi2002.pdf).

The bound leaves open families where every automorphism subgroup has
either orbit entropy or log largest conjugacy class comparable with
$`\log N`$. The general case is open.

## Internal review

A second Codex session independently reviewed the full argument on
27 December 2026. It checked (1)–(9), the implication for worst-start
mixing and the tensor example against the two stated inputs from Salez
and Kassabov. In particular it checked that successive restrictions
of the unmatched path measures keep their earlier orbit supports
disjoint, and that the marginal walks after transport are correct even
conditional on the pair of histories. The review also checked the
conditionings in (5) and the martingale estimate, the constants in the
tail sum and the tensor gap calculation. It found no mathematical gap.

The reviewed draft has SHA-256
`dd2394fb789a6c325a4b6c2499f36b4b3e2bd7284716af3258d6ab23b1df1d52`.
Only Markdown layout, cross-references and this review record changed
after review. The review did not assess priority or verify the cited
theorems independently. No Lean check was performed.
