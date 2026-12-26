# Equality and stability for bounded link supports

The [block construction](blocks.md) uses a sufficient condition for avoiding a
generalized star. We determine when its incidence bound is attained and how
much of the same structure survives a deficit. The condition matters. In the
[49-vertex example](blocks.md), the theorem describes all optimizers with the
support restriction, while a star-free family outside that class has more edges.

Let $`E`$ be a family of $`r`$-sets on $`n`$ points, and let
$`1\le i`$, $`i+2\le r\le k=i+t`$. For an $`i`$-set $`P`$, write
$`B(P)=P\cup\bigcup_{F\in E,\ P\subseteq F} F`$.
Suppose $`|B(P)|\le k`$ for all $`P`$. Put
```math
 D=\binom ni\binom t{r-i}-|E|\binom ri.
```
Write $`\partial_j\mathcal B`$ for all $`j`$-subsets of members of $`\mathcal B`$.
An $`i`$-packing of $`k`$-sets covers each $`i`$-set at most once.
A Steiner system $`S(i,k,n)`$ covers each exactly once.

**Theorem.** We have $`D\ge0`$. Equality holds precisely for
$`E=\partial_r\mathcal B`$ with $`\mathcal B`$ a Steiner system $`S(i,k,n)`$,
and the design is recoverable from $`E`$. For arbitrary $`D`$ there is an
$`i`$-packing $`\mathcal B`$ of $`k`$-sets with $`\partial_r\mathcal B\subseteq E`$ and
```math
 \binom ni-|\partial_i\mathcal B|\le\binom ki D,\qquad
 |E\setminus\partial_r\mathcal B|\le\left(\binom kr-1\right)D.
```

## Proof and prior work

The complete-link argument is due to Rachel Kirsch and Jamie Radcliffe,
[*Many cliques in bounded-degree hypergraphs*](https://doi.org/10.1137/22M1507565),
[Lemmas 43 and 44](https://arxiv.org/pdf/2207.02336v2#page=15).
We use their single-point exchanges and keep track of the first deficient
link. They suggest a stability question [after Theorem 49](https://arxiv.org/pdf/2207.02336v2#page=17).
All numbering below refers to the second arXiv version.

At most $`\binom t{r-i}`$ edges contain $`P`$. Call $`P`$ good if equality holds.
Then $`|B(P)|=k`$ and all $`r`$-sets in $`B(P)`$ through $`P`$ occur. Summing
the local deficits gives $`D`$, so at most $`D`$ sets are bad.

If $`P`$ is good and $`Q`$ is obtained by one exchange inside $`B(P)`$, every
point of $`B(P)`$ lies in an $`r`$-subset there containing $`P\cup Q`$, since
$`r\ge i+2`$. Thus $`B(P)\subseteq B(Q)`$ and equality follows by the cap,
even if $`Q`$ is bad.

Keep the distinct sets $`B(P)`$ that never occur as $`B(Q)`$ for a bad $`Q`$.
Inside each retained set, exchanges now reach every $`i`$-subset, and all
have the same block. This gives the packing and its entire $`r`$-shadow.
Every uncovered $`i`$-set is in a discarded block, as is every discarded edge
by choosing any of its $`i`$-subsets. Each discarded block contains at most
$`\binom kr-1`$ edges. Otherwise it has size $`k`$ and every $`i`$-set in it
is good. This proves both estimates.

For $`D=0`$ we obtain the claimed design. Conversely, in its $`r`$-shadow
each $`B(P)`$ equals the unique block through $`P`$. This also proves
recovery. The **attained maximum** under the support restriction reaches
the incidence bound exactly when the design exists.

## Cliques of a hypergraph

Let $`H`$ be $`s`$-uniform with $`s=i+1`$, and let each $`i`$-set be in at
most $`t`$ edges. Take $`E`$ to be its $`r`$-cliques, those $`r`$-sets all of
whose $`s`$-subsets belong to $`H`$. Each point of $`B(P)\setminus P`$
extends $`P`$ to an edge of $`H`$, so the support bound applies.

[Kirsch and Radcliffe, Theorems 47 and 51](https://arxiv.org/pdf/2207.02336v2#page=16)
give the two bounds and the constructions. Applying their Lemma 44 to the
**clique family** gives negative answers to both parts of
[Problem 2](https://arxiv.org/pdf/2207.02336v2#page=19) for strictly larger
cliques. The paper's parameters $`(s,t,r)`$ correspond to $`(i+1,r,k)`$
here.

[Blake Stone's December 25 manuscript, Section 4](https://github.com/blakestone-x/math/blob/59969600592d72c8e378f74ed107ed6e1c4cd407/Combinatorics/Kirsch-Nir-Conjecture24-Kirsch-Radcliffe-Problem2-Localized-Hypergraph-Equality-20261225/manuscript.md#L118-L135)
already gives both strict-gap equality classifications and a six-vertex
counterexample at the endpoint. Stone derives them from the localized
inequalities of Sections 2 and 3. Here the equality statements are the
zero-deficit cases of the two quantitative bounds below. The proof uses
the clique family directly. The [rounded bound and its equality
cases](rounded.md) address a different question, when the vertex count
precludes the required Steiner system.

* **Fixed vertex count.** $`D=0`$ exactly for the $`s`$-shadow of a Steiner
  system $`S(i,k,n)`$. Indeed the $`r`$-shadow forces the whole $`s`$-shadow
  into $`H`$. Every $`i`$-set already has degree $`t`$, leaving no further edge.
  Conversely that shadow attains the bound. More generally the packing above
  leaves at most $`\binom ks D`$ edges of $`H`$ outside its $`s`$-shadow.
  Count their incidences with uncovered $`i`$-sets, using $`s\binom ks=t\binom ki`$.
* **Fixed edge count.** $`D_e=|H|\binom kr-|E|\binom ks\ge0`$, with equality
  exactly for the $`s`$-shadow of an $`i`$-packing of $`k`$-sets. More precisely,
  let $`\mathcal B`$ be **all** $`k`$-cliques of $`H`$. They form such a packing
  since a shared $`i`$-set would have degree greater than $`t`$. Set
  $`m=|H\setminus\partial_s\mathcal B|`$ and
  $`e=|E\setminus\partial_r\mathcal B|`$. Then

```math
 m\binom kr = D_e + e\binom ks
 \le \left(1+\left(\binom kr-1\right)\binom ri\right) D_e,
 \qquad m\le \binom ri D_e.
```

To prove the second assertion put $`h=r-i\ge2`$. For each $`i`$-set write
$`d,x`$ for its degrees in $`H,E`$. We have $`x\le\binom dh`$ and
$`d\binom th-tx\ge0`$ by monotonicity of $`\binom{d-1}{h-1}`$ for $`d>0`$.
If $`0\lt x\lt\binom th`$, the loss is at least $`t`$. This is immediate for
$`d=t`$. For $`h\le d\lt t`$, multiplying the loss by $`h`$ gives at least
```math
 dt\left(\binom{t-1}{h-1}-\binom{d-1}{h-1}\right)\ge dt\ge ht.
```
Summing the losses and using $`s\binom ks=t\binom ki`$ gives
$`b\binom ks\le\binom ri D_e`$, where $`b`$ counts the deficient links with
positive clique degree.

Every $`r`$-clique outside the retained blocks lies in the block of one of
these $`b`$ links. Start at any $`i`$-subset of the clique. If it is good,
follow exchanges until the first bad set. If there is none, every $`r`$-set
in that block occurs, giving a $`k`$-clique of $`H`$. A bad set reached this
way still has the same block, so its clique degree is positive.
Thus $`e\le(\binom kr-1)b`$. Removing both shadows from the definition
of $`D_e`$ gives the displayed identity and bounds. In particular $`D_e=0`$
forces $`m=0`$. Conversely an $`s`$-shadow of a packing has degree at most
$`t`$ and supplies at least the matching number of $`r`$-cliques.

## The endpoint

If $`r=s`$, every edge is itself a clique. The four-cycle with
$`i=1,t=2`$ attains both equalities but contains no triangle.
The next example has a Steiner system available at the same parameters. On the residues modulo 13 the translates of $`\{0,1,3,9\}`$
give an $`S(2,4,13)`$. Separately, translate $`\{0,1,4\}`$, $`\{0,2,7\}`$
and their negatives. The resulting 52 triples have pair degrees two.
The triples through $`\{0,1\}`$ have third points 4 and 10, but
$`\{0,4,10\}`$ is absent. Thus even the first triple cannot lie in a
complete four-set. Here $`r=s=3`$, and again both bounds are attained.

## Checks

[Local links](StarLocal.lean), [exchanges](StarWalk.lean),
[recovery and equality](StarSteiner.lean), [stability](StarStability.lean),
[the vertex bound](StarCliques.lean), [the edge bound](StarCliquePacking.lean),
[its stability version](StarCliqueDefect.lean) and both endpoint examples
([four](StarCycle.lean) and [thirteen](StarTriple.lean) points) are in the
[Lean replay](verify_suffix.sh). From this directory run
`python3 -I -B clique_check.py` for [independent finite tests](clique_check.py).
The seven parameter rows cover 61,710 labelled cases. Independently generated
packing and Steiner shadows agree with all 85 edge and 13 vertex equality
cases, respectively. The tests also check both stability estimates.
