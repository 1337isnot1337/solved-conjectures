# Two disjoint chains contain every cyclic six-cut of the initial cap

In the retained conditional seven-owner class, the
[fully partition-critical five-cubic path cap](SEVEN-OWNER-BOUNDARY-RESPONSE.md#8-an-opposite-pair-coupling-excludes-every-proper-cap-quotient)
has no cyclic cut of size below six. Every cyclic six-cut crosses one
of the two internal path edges. Orienting its shore toward the two-cubic
side gives two nested families, and every shore in one family is disjoint
from every shore in the other.

Between distinct nested shores, the ordinary layer is connected, has
even order and has boundary eight or ten. This organizes the six-cuts. A separate
[original-minimum prefix replacement](ORIGINAL-SIX-CHAIN-PREFIX-BOUND.md)
bounds their lengths; the layer and remaining-region orders are still open.
Globally, at most two three-owner sets occur on the smaller-labelled sides
of any nontrivial five-cut of the exposed graph. A choice of the forbidden
path cap avoids both sets and therefore has no cyclic cut of size at
most six. This selected cap is still fully partition-critical. A stronger simultaneous
choice raises every exposed five-cut contribution to at least eight. Any
remaining cyclic cut of size seven must then consist of an exposed six-cut,
one path edge and no separated attachment.
The [six-cut label continuation](SIX-CUT-LABEL-PACKING-AND-CAP-CHOICE.md)
further chooses a cap with no cyclic cut through seven, or exactly one
specified triangle in an explicit majority-owner exception.
The [original conditional gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
and the missing-boundary alternative remain open.

## 1. Exact graph and cut data

Keep the exposed graph $`\Gamma`$ and its seven distinct owners $`W`$
from the [boundary-rigidity theorem](GAMMA-BOUNDARY-RIGIDITY.md).
The owners have degree four in $`\Gamma`$; every other vertex has
degree five. The [strengthened cut profile](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile)
gives the following facts.

- $`\Gamma`$ is four-edge-connected. A shore with both sides of size
  at least two has cut at least five, and such a five-cut separates the
  owners three versus four.
- Add a new tip joined once to each owner, obtaining
  $`G_{\mathrm{tip}}`$. Every nonempty proper ordinary nonsingleton
  shore has cut at least eight. Equivalently, for
  $`\varnothing\ne U\subsetneq V(\Gamma)`$ with $`|U|\ge2`$,

```math
\delta_\Gamma(U)+|U\cap W|\ge8. \tag{CH1}
```

Here $`\delta`$ denotes cut size. Form $`J`$ by adjoining the cubic
path $`t_1t_2t_3t_4t_5`$, with attachment owners

```math
(a,b)\text{ at }t_1,\quad c\text{ at }t_2,\quad
d\text{ at }t_3,\quad e\text{ at }t_4,\quad(f,g)\text{ at }t_5.
```

All seven owners are distinct. Its forbidden boundary has majority
owners $`a,b,d,f,g`$ and minority owners $`c,e`$, up to global
negation. The coupled extension proves that $`J`$ is nonflow and fully
partition-critical, with five cubics and every ordinary vertex quintic.
The cut argument below only uses the displayed graph and cut data.

A cut is *cyclic* when both induced shores contain a cycle. For
$`U\subseteq V(\Gamma)`$ and $`F\subseteq\{t_1,\ldots,t_5\}`$,
let $`p(U,F)`$ count the attachment edges with exactly one end in
$`U\cup F`$. Then

```math
\delta_J(U\cup F)=\delta_\Gamma(U)+\delta_{P_5}(F)+p(U,F).
\tag{CH2}
```

## 2. Cyclic six-cuts have exactly two locations

Suppose $`\delta_J(U\cup F)\le6`$ and both shores contain a cycle.
Both $`U`$ and its complement in $`\Gamma`$ have at least two
vertices. If $`U`$ is empty, its shore is a subgraph of the path and
is a forest. If $`U`$ is a singleton, that vertex has at most one
attachment into the cap forest, so adjoining it cannot create a cycle.
This holds even when the cap shore has several components. Complementing
handles a complementary ordinary shore of size at most one.

Also $`F`$ is neither empty nor the whole cap. For $`F=\varnothing`$,
the cut is the ordinary $`G_{\mathrm{tip}}`$ cut of $`U`$, of size
at least eight by CH1. The whole-cap case follows by complementing.
Thus $`\delta_\Gamma(U)\ge5`$ and $`\delta_{P_5}(F)\ge1`$.
CH2 forces

```math
\delta_\Gamma(U)=5,\qquad \delta_{P_5}(F)=1,\qquad p(U,F)=0.
\tag{CH3}
```

The cut has size exactly six. A one-edge cut of the path is a prefix
or suffix. Its attachment count must be three or four by the five-cut
label rule. The end edges give two or five attachments and are excluded.
Only $`t_2t_3`$ and $`t_3t_4`$ remain. Put
$`A=\{a,b,c\}`$ and $`B=\{e,f,g\}`$. Orient each shore toward
its two-cubic side. Every cyclic six-cut has one of the forms

```math
\begin{aligned}
&U\cup\{t_1,t_2\},
&&\delta_\Gamma(U)=5,\quad U\cap W=A,
\\ &V\cup\{t_4,t_5\},
&&\delta_\Gamma(V)=5,\quad V\cap W=B.
\end{aligned}
\tag{CH4}
```

Conversely, each shore in CH4 gives a cyclic six-cut. Its ordinary
shore and complement are connected: two components would each have
boundary at least four, while the total boundary is five. The two-cubic
side has three attachments into its connected ordinary shore, and the
three-cubic side has four. Both therefore contain a cycle.

## 3. Each three-label family is a chain

Let $`U,V`$ be five-shores of $`\Gamma`$ with label set $`A`$,
neither containing the other. Write

```math
I=U\cap V,\quad O=V(\Gamma)\setminus(U\cup V),\quad
X=U\setminus V,\quad Y=V\setminus U.
```

Both $`X,Y`$ are nonempty and avoid $`W`$. An unmarked singleton
has cut five; an unmarked nonsingleton has cut at least eight by CH1.
The posimodular identity gives

```math
10=\delta_\Gamma(X)+\delta_\Gamma(Y)+2e_\Gamma(I,O). \tag{CH5}
```

Hence $`X,Y`$ are singletons and $`e_\Gamma(I,O)=0`$.
Both $`I,O`$ contain at least three owners, so their cuts are at least
five. Submodularity now gives

```math
10=\delta_\Gamma(I)+\delta_\Gamma(O)+2e_\Gamma(X,Y),
```

forcing both cuts to be five and $`e_\Gamma(X,Y)=0`$. But

```math
\delta_\Gamma(U)=\delta_\Gamma(I)+5-2e_\Gamma(I,X)
```

is even, contradicting $`\delta_\Gamma(U)=5`$. Thus the
$`A`$-family is nested. The same proof applies to the $`B`$-family.

## 4. Shores from the two chains are disjoint

Let $`U`$ be an $`A`$-five-shore and $`V`$ a $`B`$-five-shore.
Suppose $`I=U\cap V\ne\varnothing`$. This intersection avoids
all owners; its outside $`O=V(\Gamma)\setminus(U\cup V)`$
contains $`d`$ and no other owner. If $`|I|\ge2`$, CH1 and
four-edge-connectivity give $`\delta_\Gamma(I)\ge8`$ and
$`\delta_\Gamma(O)\ge4`$, contradicting

```math
10=\delta_\Gamma(I)+\delta_\Gamma(O)
       +2e_\Gamma(U\setminus V,V\setminus U). \tag{CH6}
```

Thus $`I`$ is an unsupported singleton of degree five. If
$`|O|\ge2`$, CH1 gives $`\delta_\Gamma(O)\ge7`$, again
contradicting CH6. Therefore $`O=\{d\}`$ has cut four. Equation
CH6 now reads $`10=5+4+2e`$, which is impossible. The two ordinary
shore families, and consequently the two cap-shore families in CH4,
are disjoint.

## 5. Layers are connected, even and have boundary eight or ten

For distinct members $`U\subsetneq V`$ of either ordinary chain,
put $`L=V\setminus U`$. It avoids $`W`$, and

```math
\delta_\Gamma(L)=10-2e_\Gamma(U,V(\Gamma)\setminus V). \tag{CH7}
```

Its boundary is even, so it cannot be a singleton of degree five.
CH1 gives boundary at least eight. Hence its boundary is eight or ten,
and the two five-interfaces share at most one physical $`\Gamma`$ edge.

The layer is connected. Otherwise its components each have boundary at
least five. CH7 forces exactly two components, both singleton quintics
$`x,y`$, with $`xy`$ absent. Put $`a_x=e_\Gamma(x,U)`$ and
$`a_y=e_\Gamma(y,U)`$. Since both outer cuts have size five,
$`a_x+a_y=5`$. Each of $`U\cup\{x\}`$ and $`U\cup\{y\}`$
contains the same three owners, with the other four in its complement.
Its cut is at least five. But

```math
\delta_\Gamma(U\cup\{x\})=10-2a_x,\qquad
\delta_\Gamma(U\cup\{y\})=10-2a_y
```

force $`a_x,a_y\le2`$, a contradiction. All layer vertices are
quintic, so the even boundary also forces $`|L|`$ even.

In $`J`$ the layer is entirely ordinary with the same boundary.
Two nested six-interfaces share their fixed physical cap edge and at
most one additional $`\Gamma`$ edge.

## 6. All three-label five-cut sets are pairwise disjoint

Orient every nontrivial five-cut of $`\Gamma`$ toward its unique
three-owner side. This is unambiguous because $`|W|=7`$. Section 3
shows that each fixed three-owner set gives a nested family.

Suppose shores $`U,V`$ have distinct three-owner sets $`A,B`$.
Use $`I,O,X,Y`$ as in Section 3. If $`|A\cap B|=1`$, each of
$`X,Y`$ contains two owners. CH1 gives both cuts at least six,
contradicting

```math
10=\delta_\Gamma(X)+\delta_\Gamma(Y)+2e_\Gamma(I,O). \tag{LP1}
```

If $`|A\cap B|=2`$, then $`I`$ contains two owners and $`O`$
contains three. CH1 gives $`\delta_\Gamma(I)\ge6`$, while the
nontrivial-cut lower bound gives $`\delta_\Gamma(O)\ge5`$.
This contradicts

```math
10=\delta_\Gamma(I)+\delta_\Gamma(O)+2e_\Gamma(X,Y). \tag{LP2}
```

Therefore distinct three-owner sets are disjoint, and at most two occur
among the seven owners. Section 4 applies to any two disjoint triples,
with their remaining owner playing $`d`$. Their actual shores are
disjoint as well. Thus **all** nontrivial five-cuts of $`\Gamma`$,
not only those active for a preselected cap, form at most two mutually
disjoint nested three-label families.

## 7. A cap choice avoids every cyclic six-cut

Let $`c,e`$ be the two minority owners of the missing boundary and
let $`M=W\setminus\{c,e\}`$ be its five majority owners.
Choose any $`d\in M`$ as the center port. Partition the remaining
four majority owners into an ordered pair of unordered two-sets
$`(A_0,B_0)`$. There are $`\binom42=6`$ such assignments.
Attach $`A_0,c,d,e,B_0`$ to the five path vertices in order.

The endpoint triples are $`\{c\}\cup A_0`$ and
$`\{e\}\cup B_0`$. Each of the at most two global five-cut label
sets excludes at most one assignment. It must contain exactly the
appropriate minority owner, omit $`d`$, and specify the two majority
owners on that end. A set of any other shape excludes none. At least
four of the six assignments consequently avoid both global label sets.

For any remaining assignment the cap still represents exactly the
original missing boundary up to global sign, so it is nonflow and,
by the coupled-extension theorem, fully partition-critical. CH2–CH4
would turn any cyclic cut of size at most six into a five-cut of
$`\Gamma`$ with one of its two endpoint triples. Both were avoided.
Thus

```math
\text{the selected forbidden cap has no cyclic cut of size at most six}.
\tag{LP3}
```

It has five cubic vertices inducing a path and every ordinary vertex
quintic. Its center may be any preselected majority owner. This is a
fixed set-partition count, not graph enumeration.

## 8. A simultaneous choice raises every five-cut contribution to eight

Write the path's owner groups as $`L,c,d,e,R`$, where $`L,R`$ are
disjoint majority pairs and $`d`$ is the remaining majority owner.
For a three-owner set $`A`$ and a path-vertex set $`F`$, put

```math
\mathop{\mathrm{cost}}_A(F)=\delta_{P_5}(F)
             +|A\mathbin{\triangle}\mathop{\mathrm{ports}}(F)|. \tag{CC1}
```

This is the cap contribution in CH2 for an ordinary shore with owner
set $`A`$. Its cost is at most two for some $`F`$ if and only if at
least one of the following conditions holds:

1. $`L\subseteq A`$ or $`R\subseteq A`$.
2. $`A`$ is disjoint from $`L\cup\{c\}`$ or from $`R\cup\{e\}`$.
3. $`A=\{c,d,e\}`$.

To prove the classification, a path boundary of zero means the empty
or whole path, giving cost three or four. A path boundary of one means
a prefix or suffix, carrying two, three, four or five ports. A two-port
end must be contained in $`A`$, giving condition 1. A three-port end
must equal $`A`$, already covered by that condition. A four-port prefix
must contain $`A`$, equivalent to disjointness from its complementary
three-port end, giving condition 2. A five-port end differs from
$`A`$ in at least two places and cannot have total cost at most two.

A path boundary of two requires the port set to equal $`A`$.
Such a path shore is an interior interval or a union of two end
intervals. The latter has at least four ports. The only interior
interval with three ports is $`\{t_2,t_3,t_4\}`$, giving condition 3.
Boundary at least three cannot work. Conversely the indicated end,
prefix or middle interval realizes cost at most two in each case.

For a single triple $`A`$, the following choices avoid all three
conditions. Put $`r=|A\cap\{c,e\}|`$.

- If $`r=0`$, choose $`d\in A`$ and put its other two majority
  owners on different ends.
- If $`r=2`$, let $`a`$ be its sole majority owner and choose
  $`d\ne a`$.
- If $`r=1`$, choose $`d`$ outside its two majority owners and put
  those owners on different ends.

In the first and third cases neither end pair is contained in $`A`$,
both end triples meet $`A`$, and condition 3 fails. In the second
case $`A`$ cannot contain an end pair, meets both end triples through
$`c,e`$, and differs from $`\{c,d,e\}`$.

By Section 6 there are at most two global triples, and they are disjoint.
If there are two, their unordered minority counts can only be
$`(0,2),(1,1),(0,1)`$; two zero-minority triples would require six
majority owners. All cases admit the single-triple choices simultaneously:

- For $`(0,2)`$, choose $`d`$ in the zero-minority triple. Put its
  other two owners on different ends, pairing them with the other two
  remaining majority owners. The two-minority triple's majority owner
  is not $`d`$.
- For $`(1,1)`$, choose the unique majority owner outside both triples
  as $`d`$, and give each end one majority owner from each triple.
- For $`(0,1)`$, choose $`d`$ in the zero-minority triple, and give
  each end one of its remaining owners and one majority owner from the
  other triple.

Thus a forbidden cap can be chosen so that

```math
\mathop{\mathrm{cost}}_A(F)\ge3
\quad\text{for every global three-owner five-cut set }A
\text{ and every }F. \tag{CC2}
```

Complementing $`F`$ handles the four-owner orientation. The cap is
still nonflow and fully partition-critical by the same
[coupled-extension theorem](SEVEN-OWNER-BOUNDARY-RESPONSE.md#8-an-opposite-pair-coupling-excludes-every-proper-cap-quotient).
For a cyclic cut of size at most seven, the singleton and empty-cap
guards in Section 2 still apply. Equation CH2, together with CC2,
then leaves exactly

```math
\delta_\Gamma(U)=6,\qquad
\delta_{P_5}(F)=1,\qquad p(U,F)=0. \tag{CC3}
```

Every remaining cyclic cut of size seven therefore crosses a single
path edge and separates exactly its prefix or suffix attachment set.
This does not exclude that remaining family.

## 9. What remains open

Either chain can be empty. Its innermost piece contains three owners
when present, and a central region retains $`d`$. The proofs here do not
bound any endpiece, layer or central-region order. The separate
[prefix bound](ORIGINAL-SIX-CHAIN-PREFIX-BOUND.md) preserves the exact
original marked response class and bounds the chain lengths, but does
not assert preservation of every arbitrary charge or reconstruction
history. The finite list of interface label sets does not itself imply a finite core or nonvanishing.
The cap choice here removes cyclic six-cuts for a selected representative.
The [later simultaneous choice](SIX-CUT-LABEL-PACKING-AND-CAP-CHOICE.md)
leaves either no cyclic cut through seven or one specified triangle.
Neither argument realizes a missing boundary vector or bounds the
representative's order.

## Written-proof review

The coordinating and independent five-flow reviewers passed the complete
actual CH1–CH7 draft. Both checked the singleton and complementary forest
guards, exact cyclic-six classification, both uncrossing arguments,
parity exclusions and connected even layers. The independent reviewer
also reopened the saved EC cut profile and UC cap consequence.
Both reviewers also passed the complete actual saved proof and both
navigation diffs at the reviewed hashes. Scoped Markdown, dependency
targets and whitespace checks passed; the final change records only
these completed reviews.
No enumeration, numerical test or formal verification is claimed.

The coordinating and independent Mahler reviewers also passed the complete
actual LP1–LP3 draft and its saved cut-profile, cap and chain dependencies.
They checked the global label packing and the symbolic six-choice
avoidance. Both reviewers also passed the complete actual saved extension
and both navigation diffs at the reviewed hashes. The final change records
only these completed reviews.

The coordinating and independent Mahler reviewers passed the complete
actual CC1–CC4 draft. They checked the exhaustive small-cost classification,
all simultaneous choices and the remaining cyclic-seven profile.
Both reviewers also passed the complete actual saved extension and both
navigation diffs at the reviewed hashes. The final change records only
these completed reviews.
