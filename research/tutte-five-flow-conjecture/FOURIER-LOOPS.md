# A concrete tensor nonvanishing target for the 5-flow problem

Status: proved tensor identities and sufficient nonvanishing criteria, with an
unresolved general contraction theorem. This is working material for issue
[#362](https://github.com/1337isnot1337/solved-conjectures/issues/362), not a
resolution. The objective is to prove strict nonvanishing of a fixed tensor on
every bridgeless cubic graph. The graph and tensor encodings below are exact.

## 1. One real tensor, independent of the graph

Let $`G`$ be a loopless cubic multigraph, with $`n`$ vertices. On the four
indices $`0,1,2,3`$, define a real symmetric cubic tensor $`A(t)`$ by

```math
A_{000}(t)=3,\qquad A_{0ii}(t)=-1\quad(1\leq i\leq3),
\qquad A_{123}(t)=\sqrt t,
```

including permutations of the displayed indices; all other entries are zero.
Contract equal indices along every edge, with the ordinary Euclidean pairing,
and call the result $`P_G(t)`$. This is a polynomial with integer coefficients:
every surviving labeling has an even number of vertices of type $`123`$.

**Exact identity.** If $`F_G(5)`$ is the number of nowhere-zero flows over
$`\mathbb F_5`$, then

```math
P_G(5)=2^n F_G(5).
```

Consequently the required tensor theorem is

```math
G\text{ bridgeless and cubic}\quad\Longrightarrow\quad P_G(5)>0.
```

Here positivity can be replaced by nonvanishing, because the exact identity
already makes the contraction nonnegative. This fixes a particular tensor and
a particular graph class; it is not an assertion about generic tensors.

### Proof of the identity by a regular simplex

Take five vectors in $`\mathbb R^4`$:

```math
v_5=(2,0,0,0),\qquad
v_\epsilon=\left(-\frac12,
 \frac{\sqrt5}{2}\epsilon_1,
 \frac{\sqrt5}{2}\epsilon_2,
 \frac{\sqrt5}{2}\epsilon_3\right),
\quad \epsilon_1\epsilon_2\epsilon_3=1.
```

They satisfy $`v_a\cdot v_b=5\delta_{ab}-1`$. Character orthogonality for
the flow equations gives

```math
F_G(5)=5^{-n}\sum_{a:V(G)\to\{1,\ldots,5\}}
       \prod_{uv\in E(G)}(5\delta_{a(u),a(v)}-1).
```

Thus $`F_G(5)`$ is the contraction of the third-moment tensor

```math
T=\frac15\sum_{a=1}^{5}v_a^{\otimes3}.
```

Directly summing the five vectors yields
$`T_{000}=3/2`$, $`T_{0ii}=-1/2`$, $`T_{123}=\sqrt5/2`$, and zero in all
other cases, up to permutation. Hence $`T=A(5)/2`$, proving the claim.

The character representation is a standard dependency; see the flow example
in [Freedman, Lovasz and Schrijver, *Reflection positivity, rank connectivity,
and homomorphism of graphs*](https://homepages.cwi.nl/~lex/files/hom-final.pdf).
The tensor above makes the remaining nonvanishing question explicit.

## 2. Expansion into 4-flow sections

For a spanning subgraph $`H\subseteq G`$, let $`n_i(H)`$ count its vertices
of degree $`i`$. Write $`F_H(4)`$ for its nowhere-zero flow count over
$`\mathbb F_2^2`$, with isolated vertices imposing no extra factor and the
empty edge set contributing one. Then

```math
P_G(t)=
\sum_{\substack{H\subseteq G\\d_H(v)\in\{0,2,3\}}}
 (-1)^{n_2(H)}3^{n_0(H)}t^{n_3(H)/2}F_H(4).
```

**Proof.** In a surviving contraction term, let $`H`$ consist of the edges
with a nonzero index. The local patterns are: no selected edge, two selected
edges with the same index, or three selected edges with distinct indices.
Identify the indices $`1,2,3`$ with the nonzero vectors of $`\mathbb F_2^2`$.
Those patterns are precisely the flow conservation equations. Their respective
vertex weights are $`3,-1,\sqrt t`$. Summing over labelings with a fixed
support proves the formula. The handshaking identity shows $`n_3(H)`$ is even.

This is a useful section expansion: the inner contractions are nonnegative
integer 4-flow counts. The only remaining signs are the explicitly located
degree-two factors.

Equivalently, suppress degree-two vertices in components of $`H`$ containing
degree-three vertices. If the resulting cubic multigraph is $`K`$ and $`c`$
components of $`H`$ are cycles, then $`F_H(4)=3^c\tau(K)`$, where $`\tau`$
counts proper three-edge-colorings. A loop in $`K`$ makes $`\tau(K)=0`$.

## 3. A strictly positive contracted section for every graph

Write $`P_G(t)=\sum_j a_j(G)t^j`$. Its constant coefficient is strictly
positive for every loopless cubic graph, including ones with bridges:

```math
a_0(G)=3^n\int_{(S^2)^V}
             \prod_{uv\in E(G)}(1-s_u\cdot s_v)\,d\sigma^V(s)>0.
```

Here $`\sigma`$ is uniform probability measure on the unit sphere in
$`\mathbb R^3`$.

**Proof.** Expand the product in the integral. Reflection symmetry kills
odd degrees at each vertex, so only degrees zero and two survive. At a
degree-two vertex,
$`\int s_i s_j\,d\sigma=\delta_{ij}/3`$. Each selected cycle therefore
contributes three choices of a propagated index, a factor $`3^{-1}`$ at
each vertex, and a minus sign at each edge. Multiplication by $`3^n`$
gives exactly the $`n_3(H)=0`$ part of the section expansion.

Each factor in the integrand is nonnegative and is strictly positive except
when its endpoint vectors agree. These exceptional sets have measure zero;
there are finitely many edges and no loops. This proves strict positivity.

Jensen's inequality also gives the quantitative bound

```math
a_0(G)\geq 3^n(2/e)^{|E(G)|}>0,
```

because for independent uniform unit vectors
$`\mathbb E\log(1-s_u\cdot s_v)=\log2-1`$.

The sphere-to-loop expansion is standard in the $`O(N)`$ model; compare
[Blote and Nienhuis, *Fully Packed Loop Model on the Honeycomb
Lattice*](https://pure.uva.nl/ws/files/2898916/501_5272y.pdf).
The argument above applies directly to the present finite cubic multigraph.
It proves a nonvanishing contracted section, while the next step must show
that the branching sections cannot cancel it at $`t=5`$.

## 4. An arithmetic noncancellation certificate

Let $`\nu_5(a)`$ be the exponent of $`5`$ dividing a nonzero integer $`a`$.
Set

```math
r=\min_{j:a_j\ne0}\bigl(\nu_5(a_j)+j\bigr),\qquad
L=\{j:\nu_5(a_j)+j=r\}.
```

If

```math
\sum_{j\in L}\frac{a_j5^j}{5^r}\not\equiv0\pmod5,
```

then $`P_G(5)\ne0`$, and $`G`$ has a nowhere-zero 5-flow. In particular,
a unique minimum suffices.

**Proof.** Divide the contraction by $`5^r`$ and reduce modulo five. All
terms outside $`L`$ vanish and the displayed residue survives. This certificate
uses the 4-flow sections, without assuming a 5-flow or selecting one first.

For example, the Petersen graph gives

```math
P_G(t)=53010-4500t+960t^2+180t^3+270t^4.
```

The respective term valuations at $`t=5`$ are $`1,4,3,4,5`$. The unique
minimum proves nonvanishing, independently of explicitly finding a flow.
Its exact contraction is $`P_G(5)=245760=2^{10}\cdot240`$.

This is a sufficient criterion, not yet a universal theorem for bridgeless
graphs. In particular, a unique minimum is not universal: the twelve-vertex
example stored in the verifier has three minimum-valuation terms. Their sum
still survives modulo five. One must control the entire leading residue,
and any further cancellation, rather than infer the general claim from the
first examples.

The combined leading residue is not universal either. An eighteen-vertex
bridgeless control in the verifier has

```math
\begin{aligned}
P_G(t)={}&401973600-9513840t-1552716t^2-95640t^3-61428t^4
\\ &+30000t^5+20748t^6+5928t^7+852t^8+48t^9.
\end{aligned}
```

Its three lowest-valuation terms have valuation two and cancel modulo
$`5^3`$. The next digit survives: $`P_G(5)=2^{18}\cdot6000`$ has valuation
three. Thus a general argument needs to handle lifting after leading
cancellation, even for bridgeless graphs.

There is a useful existing structural constraint on the first digit.
[Agol and Krushkal, *Structure of the flow and Yamada polynomials of cubic
graphs*, Theorem 1.2 and Section 4](https://arxiv.org/abs/1801.00502)
show, with $`\mathrm{Pen}(G)`$ the signed Penrose coloring count, that

```math
a_0(G)\equiv 2^nF_G(0)
\equiv3^{n/2}\mathrm{Pen}(G)^2\pmod5.
```

Indeed, the first congruence follows from the tensor identity and
$`F_G(5)\equiv F_G(0)\pmod5`$; their relation gives the second.
In particular $`a_0(G)\equiv0\pmod5`$ for every snark, so higher digits
are essential in the cases not already covered by 4-flow existence.
Their degeneration of the golden identity supplies a precise local-algebra
lead for such a lifting argument; no higher-order nonvanishing conclusion
is being inferred from the congruence alone.

## 5. Decay of individual loop activities at girth twelve

Normalize the section sum by $`3^n`$. A connected nonempty support
$`L`$, all of whose degrees are two or three, has activity

```math
w(L)=(-1)^{n_2(L)}3^{-n_2(L)-n_3(L)}5^{n_3(L)/2}F_L(4).
```

The complete normalized contraction is the sum of products of these
activities over vertex-disjoint supports. Thus counting how many
supports can occur matters in addition to bounding each activity.

**Activity bound.** Suppose the ambient cubic graph has girth at least
twelve. Put

```math
a=\frac{5\sqrt5}{12}\,2^{1/12},\qquad
b=\frac{41}{75}\,2^{1/12}.
```

Then every connected support with $`n_3(L)>0`$ satisfies

```math
|w(L)|\le a^{n_3(L)}b^{n_2(L)},\qquad a\lt1,\quad b\lt1.
```

A cycle of length $`\ell`$ has the separate exact activity
$`3(-1/3)^\ell`$. The estimate for branching supports retains the
cost of degree-two subdivisions; applying a girth bound only after
suppressing them would be invalid.

### A finite-girth perfect-matching estimate

We first prove that every finite simple subcubic graph $`J`$ of girth
at least twelve satisfies

```math
\mathop{\rm pm}(J)\le(5/4)^{|V(J)|}.
```

The empty graph has one perfect matching, so assume $`N>0`$.
Start with a cubic graph on $`N`$ vertices. Let $`\mu_J(z)`$ be its
matching polynomial, and give its roots equal mass $`1/N`$. We use
the standard matching-measure interpretation and real-rootedness;
see [Abért, Csikvári, Frenkel and Kun, Sections 3–4](https://real.mtak.hu/44218/1/matchings.pdf).
Here the finite moment range needed for the bound follows directly
from the self-avoiding path tree, as follows.

The matching deletion recurrence gives, at a root $`v`$,

```math
\frac{\mu_{J-v}(z)}{\mu_J(z)}
=\left(z-\sum_{u\sim v}
             \frac{\mu_{J-v-u}(z)}{\mu_{J-v}(z)}\right)^{-1}.
```

Iterating it identifies this ratio with the root resolvent of the
tree whose vertices are simple paths starting at $`v`$. Also
$`\mu'_J=\sum_v\mu_{J-v}`$. Comparing Laurent expansions shows
that the $`k`$th root moment is the mean number of closed walks of
length $`k`$ at the roots of these path trees. In particular the
roots are real: the logarithmic derivative has poles only at the
real eigenvalues of these finite trees.

For girth twelve, a simple path at depth at most ten has no neighbor
among its earlier vertices other than its predecessor. The path
tree therefore branches like the cubic infinite tree through that
depth. A closed walk of length at most twenty-two uses no deeper
outgoing edge. Consequently, if $`y`$ denotes the square of a
matching root, its moments of orders zero through eleven are exactly

```math
(1,3,15,87,543,3543,23823,163719,
 1143999,8099511,57959535,418441191).
```

These numbers are obtained by starting a walk at height zero, giving
an upward step three choices at height zero and two choices at every
positive height, and giving a downward step one choice.

If there is no perfect matching the bound is immediate. Otherwise
there is no zero matching root, and
$`N^{-1}\log\mathop{\rm pm}(J)`$ is the mean of
$`f(y)=\tfrac12\log y`$. Let $`H(y)`$ be the polynomial of degree
at most eleven agreeing with $`f`$ and $`f'`$ at the six positive
rational nodes

```math
\frac18,\quad\frac98,\quad\frac{45}{16},\quad
\frac{19}4,\quad\frac{13}2,\quad\frac{61}8.
```

Hermite's interpolation remainder has the sign of
$`f^{(12)}(y)=-11!/(2y^{12})`$, since its other factor is the
square of the product of the six node differences. Thus
$`f(y)\le H(y)`$ for every $`y>0`$. Using the displayed moments,
the exact rational calculation in
[the certificate checker](verify_loop_entropy.py) gives

```math
\mathbb E H(y)\lt\frac{11}{50}\lt\log(5/4).
```

For clarity, the calculation uses no numerical root approximation.
For the Lagrange polynomials $`l_i`$ at nodes $`t_i`$, it evaluates
the moments of

```math
H(y)=\frac12\sum_i\left[
  \log(t_i)\bigl(1-2l_i'(t_i)(y-t_i)\bigr)l_i(y)^2
  +\frac{y-t_i}{t_i}l_i(y)^2\right].
```

Every coefficient apart from the six logarithms is rational. To
enclose each logarithm, rescale its argument into $`[1,2]`$ by a
power of two and use twelve terms of

```math
\log z=2\sum_{j=0}^{11}\frac{t^{2j+1}}{2j+1}+R,
\qquad t=\frac{z-1}{z+1},\qquad
0\le R\le\frac{2t^{25}}{25(1-t^2)}.
```

The checker verifies the Hermite interpolation equations, the moment
recurrence, and both strict rational comparisons. This proves the
cubic matching estimate.

To pass to a subcubic $`J`$, let $`D`$ be the total number of
missing degree slots. If $`D=0`$ there is nothing to do. Otherwise
take a finite $`D`$-regular bipartite graph $`Q`$ of girth at least
twelve and properly color its edges with $`D`$ colors. Such graphs
exist by the standard high-girth regular-graph construction and
bipartite double cover; the matching-measure paper also recalls this
construction. For $`D=1`$ a single edge suffices. Assign a distinct
color to each missing slot $`(v,j)`$ of $`J`$.

Make one copy of $`J`$ for each vertex of $`Q`$. For an edge of
$`Q`$ with slot color $`(v,j)`$, join the two corresponding copies
of $`v`$. The resulting graph is simple and cubic. Its girth is at
least twelve: a simple cycle using added edges projects to a closed
walk in $`Q`$. An immediate backtrack in that walk would use the
same slot twice, with an intervening internal path from $`v`$ to
itself. A nonempty such segment repeats a vertex of the simple
cycle, and an empty segment retraces the added edge. Neither is
possible. The projected walk is therefore nonbacktracking and has
length at least the girth of $`Q`$. Cycles using no added edge
already lie in $`J`$.

Choosing a perfect matching independently in every copy of $`J`$
gives a perfect matching of the completed graph. Applying the cubic
bound and taking the $`|V(Q)|`$th root proves the subcubic estimate.

### Keep the subdivision cost when counting colors

Now suppose $`n_3(L)>0`$, and suppress degree-two vertices to get
the cubic multigraph $`K`$. If $`K`$ has a bridge, then
$`F_L(4)=F_K(4)=0`$. A loop at a cubic vertex also forces its
remaining edge to be a bridge, so that case is zero as well.

Let $`E_s`$ be the kernel edges that were subdivided, and put
$`s=|E_s|\le n_2(L)`$. The graph $`K-E_s`$ is simple of girth
at least twelve: all of its edges are unchanged edges between
degree-three vertices of $`L`$. Partition perfect matchings of
$`K`$ according to their intersection $`S`$ with $`E_s`$. The
remaining edges form a perfect matching of
$`(K-E_s)-V(S)`$, so the preceding estimate gives

```math
\begin{aligned}
\mathop{\rm pm}(K)
&\le(5/4)^{n_3(L)}
       \sum_{\substack{S\subseteq E_s\\S\text{ a matching}}}
            (16/25)^{|S|}
\\&\le(5/4)^{n_3(L)}(41/25)^s.
\end{aligned}
```

In a proper edge coloring of $`K`$ with three labeled colors, the
first color is a perfect matching. Its complementary cycles must
be even; each then has two choices for the other colors. On
expanding those cycles back into $`L`$, they are vertex-disjoint
cycles of length at least twelve. Their number is at most
$`(n_3(L)+n_2(L))/12`$. Hence

```math
F_L(4)\le(5/4)^{n_3(L)}(41/25)^s
                   2^{(n_3(L)+n_2(L))/12}.
```

Substitution in the activity gives the slightly sharper bound

```math
|w(L)|\le
a^{n_3(L)}\left(\frac{2^{1/12}}3\right)^{n_2(L)}(41/25)^s.
```

Using $`s\le n_2(L)`$ proves the stated estimate. The inequalities
$`a,b\lt1`$ are exact, since

```math
a^{12}=\frac{2\cdot5^{18}}{12^{12}}\lt1,
\qquad b^{12}=\frac{2\cdot41^{12}}{75^{12}}\lt1.
```

This bounds every individual branching activity, including supports
with subdivisions. It does not bound the sum over all compatible
supports or prevent cancellation of that sum. No nonvanishing
conclusion follows from the two factors being below one alone.
The matching-measure tools are established dependencies; this is a
quantitative application within the present loop expansion, not a
separate claimed resolution.

On November 29, 2026, the coordinating agent and the independent
five-flow and three-flow agents reviewed the saved proof and exact
checker. They checked the path-tree moment range, Hermite remainder,
signed logarithm intervals, completion construction, kernel matching
partition and coloring bound. The coordinating and three-flow agents
each ran the rational certificate successfully. This verifies the
individual-activity estimate and its finite arithmetic certificate;
it supplies no verification of nonvanishing of the full loop sum.

## 6. What a full contraction theorem must add

The positivity of the constant section alone is not enough. The verifier's
bridged cubic control has

```math
P_G(t)=900-360t+36t^2=36(t-5)^2.
```

It has $`a_0>0`$, but its closed contraction at five is zero. The needed
argument must therefore use bridgelessness to prevent complete cancellation.
Two concrete targets are:

1. A grouping of the section sum into nonnegative blocks with at least one
   provably positive block for every bridgeless cubic graph.
2. A graph-theoretic control of the leading arithmetic residue, allowing
   groups of tied terms and proving that some digit survives.

Plain coefficientwise positivity is already false: the Petersen polynomial
has a negative coefficient. Reflection positivity supplies positive
semidefinite connection matrices, but a proof also needs a mechanism making
the relevant pairing strictly positive.

Related Fourier and Gaussian representations were developed in
[Kuptsov, Lerner and Mukhamedjanova, *Flow polynomials as Feynman amplitudes
and their alpha-representation*](https://arxiv.org/abs/1609.01120).
They are dependencies and research leads, not a supplied general
nonvanishing theorem. No novelty claim is made for the general use of
Fourier transforms or loop expansions here.

## Reproduction

```bash
python3 research/tutte-five-flow-conjecture/verify_fourier_loops.py
python3 research/tutte-five-flow-conjecture/verify_loop_entropy.py
```

The script enumerates all $`\mathbb F_2^2`$ circulations to compute the
section polynomial, and independently enumerates nonzero $`\mathbb F_5`$
spanning-forest coordinates to check its value at five. It also checks all
64 multiplicative-Fourier coefficients of the original local flow tensor
using exact Gaussian-integer arithmetic. These finite checks supplement
the proofs above; they do not establish the unresolved graph-wide claim.
The second script checks the exact rational Hermite certificate for
the activity estimate. It does not enumerate or bound the full loop sum.
