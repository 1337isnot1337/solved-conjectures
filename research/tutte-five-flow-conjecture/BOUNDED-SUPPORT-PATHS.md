# An extremal unit-defect bisection has supporting paths of order at most five

Among **all** bisections of an original minimum five-flow counterexample
whose cut residuals are at least minus one, choose one minimizing the
number of monochromatic edges. Every path in its supporting forest then
has at most five vertices. The proof uses a balanced path exchange and
a leaf property of the common negative core.

The supporting forest may be empty. Its number of components and the
orders of the two extremal negative regions remain unbounded here. This
is a bound on supporting components, not a finite graphical-core theorem.

## 1. Minimize over all unit-defect bisections

Let $`G`$ be the original simple cubic minimum counterexample to the
nowhere-zero five-flow conjecture. For a bisection $`A`$, write

```math
\sigma_A(S)=7|S|-5|A\cap S|-3e_G(S).
```

Let $`\mathcal U`$ be the finite class of all bisections satisfying
$`\sigma_A(S)\ge-1`$ for every shore. The [adjacent private-flow
construction](ONE-UNIT-CUT-OBSTRUCTION.md#1-a-private-integer-flow-leaves-at-most-one-unit-of-deficit)
makes this class nonempty. Choose $`A\in\mathcal U`$ minimizing its
number $`m(A)`$ of monochromatic edges. This optimization imposes no
edge-supportedness condition; the chosen minimizer need not have an
edge joining its extremal regions.

Every member of $`\mathcal U`$ has a negative shore, by the saved
balanced-valuation criterion and the assumption that $`G`$ has no
five-flow. For this $`A`$, put

```math
\mathcal B=\{S:\sigma_A(S)=-1\},\qquad
R=\bigcap\mathcal B,\qquad W=\bigcup\mathcal B,\qquad
C=V(G)\setminus W.
```

The [whole-family cut identity](COLOUR-CHANGING-CORE-EXCHANGE.md#1-exact-class-and-negative-shore-family)
makes $`R,W`$ negative and $`R,C`$ nonempty and connected. Every
negative shore has selected inner and unselected outer boundary
endpoints, and contains whole monochromatic components. Complement
symmetry gives

```math
\sigma_{V(G)\setminus A}(S)=\sigma_A(V(G)\setminus S). \tag{AP1}
```

The [grouped-cycle augmentation](COLOUR-CHANGING-CORE-EXCHANGE.md#5-a-grouped-cycle-exchange-forces-a-linear-supporting-forest)
shows that the graph $`F`$ of all edges between $`R`$ and $`C`$ is
a linear forest, possibly empty. Its vertices in $`R`$ are selected;
those in $`C`$ are unselected.

## 2. Balanced supporting-path flips stay in the optimization class

Let a simple path in $`F`$ have vertex sequence
$`p_1,q_1,\ldots,p_k,q_k`$, with $`p_i\in R`$ and $`q_i\in C`$.
Put $`P=\{p_i\}`$, $`Q=\{q_i\}`$, $`X=P\cup Q`$ and
$`A'=(A\setminus P)\cup Q`$. For any shore $`T`$,

```math
d=|Q\cap T|-|P\cap T|,\qquad
\sigma_{A'}(T)=\sigma_A(T)-5d.
```

If $`d\le0`$, the residual cannot decrease. Every old negative
shore contains all of $`P`$ and none of $`Q`$, so has $`d=-k`$
and ceases to be negative.

If $`d>0`$, $`T`$ contains a vertex of $`C`$ and omits one of
$`R`$. For every old negative $`S`$, neither $`S\cap T`$ nor
$`S\cup T`$ is negative. The graphic identity therefore gives

```math
\sigma_A(T)\ge1+3e_G(S\setminus T,T\setminus S).
```

On the chosen path, let $`a`$ count edges from $`Q\cap T`$ to
$`P\setminus T`$, and $`b`$ count edges from $`P\cap T`$ to
$`Q\setminus T`$. Its endpoint degree balance is

```math
a-b=2d-\mathbf1[q_k\in T]+\mathbf1[p_1\in T]\ge2d-1.
```

All $`a`$ edges occur in the preceding difference cut. Consequently

```math
\sigma_{A'}(T)\ge1+3(2d-1)-5d=d-2\ge-1. \tag{AP2}
```

Thus $`A'\in\mathcal U`$. If it had no negative shore, it would
already give a five-flow. It need not remain edge-supported, which
is why the optimization in Section 1 uses the entire class.

## 3. Count incident monochromatic edges exactly

Let $`a_X`$ count monochromatic edges inside $`X`$, and $`b_X`$
monochromatic edges crossing its boundary. Every induced edge outside
the selected path is monochromatic: an additional bichromatic edge
would join $`R`$ to $`C`$ and form a cycle in $`F`$. Hence

```math
e_G(X)=2k-1+a_X,\qquad
|\delta_G(X)|=6k-2e_G(X)=2k+2-2a_X.
```

Flipping $`X`$ leaves every internal edge's monochromatic status
unchanged and toggles every boundary edge. Thus

```math
m(A')-m(A)=|\delta_G(X)|-2b_X
          =2k+2-2(a_X+b_X).
```

Minimality and AP2 imply

```math
a_X+b_X\le k+1. \tag{AP3}
```

This counts each monochromatic edge incident with $`X`$ once,
including internal chords. No induced-path assumption is used.

## 4. Leaves of the negative regions have same-colour neighbors

This lemma does not require minimizing $`m`$. Let $`p`$ be a leaf
of $`G[R]`$. Its exterior neighbors make it selected. Suppose its
unique neighbor inside $`R`$ is unselected, and let $`U_0`$ be that
neighbor's whole unselected monochromatic component. It lies in $`R`$.
No vertex of $`U_0`$ has an exterior neighbor, because an unselected
vertex cannot be an inner boundary endpoint of a negative shore.

Put $`s=|U_0|`$, $`e=e_G(U_0)`$ and $`Y=U_0\cup\{p\}`$.
Connectedness gives $`e\ge s-1`$. The leaf $`p`$ has exactly one
edge into $`U_0`$ and none to $`R\setminus Y`$, so

```math
\sigma_A(Y)=7s-3e-1,\qquad
e_G(Y,R\setminus Y)=3s-2e-1.
```

The disjoint-shore residual identity now yields

```math
\begin{aligned}
\sigma_A(R\setminus Y)
&=\sigma_A(R)-\sigma_A(Y)+3e_G(Y,R\setminus Y)
\\ &=2s-3e-3\le-s.
\end{aligned}
\tag{AP4}
```

For $`s\ge2`$ this violates the unit lower bound. For $`s=1`$,
the remainder is either empty, contradicting its zero residual, or
a proper negative shore inside $`R`$, contradicting the definition
of $`R`$. Therefore $`p`$ has a selected neighbor inside $`R`$.

Apply the same proof to the complementary bisection and AP1: every
leaf of $`G[C]`$ has an unselected neighbor inside $`C`$. This
argument uses neither girth nor a monochromatic-tree classification.

## 5. Every supporting path has at most five vertices

A vertex of degree two in $`F`$ has two neighbors in the opposite
extremal region. Its remaining edge stays in its own region; otherwise
it would be isolated there, forcing a singleton negative region of
residual two. It is a leaf of that region, so Section 4 makes this
remaining edge monochromatic. Every support-degree-two vertex
therefore has exactly one monochromatic incidence.

No monochromatic edge joins two such vertices. They would lie in
the same extremal region and exhaust each other's only remaining
edge there. Connectedness would make that region their two-vertex
edge. Its residual is $`7\cdot2-5\cdot2-3=1`$ if it is $`R`$;
AP1 gives the same contradiction if it is $`C`$.

Suppose a component of $`F`$ had at least six vertices. Choose four
consecutive internal vertices. They form a balanced supporting path,
all with support degree two. Their four monochromatic edges are
distinct and leave $`X`$. No additional induced bichromatic edge
exists in the forest. Thus $`a_X=0`$, $`b_X=4`$, whereas AP3 with
$`k=2`$ requires $`4\le3`$. Equivalently, the valid grouped flip
would decrease $`m`$ by two. Hence

```math
\boxed{\text{Every component of }F\text{ has at most five vertices.}}
\tag{AP5}
```

Isolated vertices can be omitted from $`F`$; if retained, they obey
the same bound. The proof needs no cyclic-six assumption beyond the
original simple cubic setup and the saved unit-defect construction.

## 6. Remaining limitation

The optimization class is nonempty, but its minimizer may have no
supporting edge. AP5 bounds neither the number of paths nor the orders
of $`R`$, $`C`$ or $`W\setminus R`$. A bounded supporting path is
not a bounded graphical response core.

A reversible exchange can still have just one supporting edge.
The theorem supplies no general escape from that configuration.
A different prescribed-pair witness or an augmentation involving
vertices outside the extremal regions remains necessary.

The [middle-region residual exchange](MIDDLE-REGION-RESIDUAL-EXCHANGE.md)
extends the optimization class's closure to arbitrary residual paths,
with an exact matching of colour changes and a global cost test. It
does not yet force an improving path.

## Written-proof review

On November 30, 2026, the coordinating and independent three-flow
researchers passed the complete actual AP1–AP5 draft. Their reviews
covered the enlarged optimization class, balanced path closure,
chord-aware cost, leaf removal and the five-vertex consequence.
Both researchers also passed the final saved file and its navigation
changes. No numerical test or formal verification was run, and no
finite-core or conjecture resolution is claimed.
