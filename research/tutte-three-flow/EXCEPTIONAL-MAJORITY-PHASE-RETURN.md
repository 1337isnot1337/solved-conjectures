# The exceptional majority pattern returns below the phase minimum

Within the retained conditional seven-owner source, the five majority
owners cannot induce $`K_2\vee\overline K_3`$. Together with the
[simultaneous cap choice](SIX-CUT-LABEL-PACKING-AND-CAP-CHOICE.md),
this gives a forbidden fully partition-critical five-cubic path cap
with no cyclic cut of size at most seven. All its ordinary vertices
are quintic.

The proof uses the actual original marked minimum $`T`$: its
five-, six- and seven-shore restrictions make a smaller two-star graph
admissible, while explicit currents force a fixed phase relation.
The [original phase minimum](MARKED-CORE.md#a-least-phase--phase-core-has-no-nontrivial-five-cut)
then gives a contradiction. No order bound, missing-vector extension
or closure of the
[upstream conditional gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
follows.

## 1. Exact source and ordinary cut thresholds

Keep the actual $`T`$ and
$`\Gamma=T-c_0-g_0-h_0`$ in the retained $`(a,b)=(0,7)`$ case.
Its [missing boundary](SEVEN-OWNER-BOUNDARY-RESPONSE.md#1-exact-source-data)
$`\beta_M`$ is $`+1`$ on the five majority owners $`M`$ and
$`-1`$ on the minority owners $`p,q`$.

Suppose $`\Gamma[M]`$ is $`K_2(u,v)`$ joined to the independent
triple $`a,b,c`$. The clique owners have all four exposed neighbors
inside $`M`$. Write the two other exposed neighbors of $`a,b,c`$ as

```math
A_1,A_2;\qquad B_1,B_2;\qquad C_1,C_2.
```

They lie in $`B=V(\Gamma)\setminus M`$. Each pair consists of
distinct vertices by simplicity; different pairs may overlap each
other or $`p,q`$. Put

```math
D=\Gamma[B]+C_1C_2,
```

where the added ordinary wire is an identifiable edge, allowed to be
parallel to an old edge. Give $`D`$ six labelled ports at
$`A_1,A_2,B_1,B_2,p,q`$. The
[order bound](GAMMA-BOUNDARY-RIGIDITY.md#8-the-precise-canvas-input-still-fails-tameness)
gives $`|B|=|V(\Gamma)|-5\ge4`$.

All three neighbors of $`c_0`$ are majority owners, as are the positive
endpoints of both marked edges. Thus $`B`$ contains neither whole mark
and no cubic. Its original induced graph is exactly $`\Gamma[B]`$.
The boundary of $`B`$ in $`T`$ has eight incidences: six exposed edges
from $`a,b,c`$ and the two marked edges entering $`p,q`$.

For $`U\subseteq B`$, let $`k(U)`$ count its incidences among the six
new ports, and put $`\chi_i=1`$ when $`C_i\in U`$, zero otherwise.
Restoring the original graph gives

```math
\delta_T(U)=\delta_{\Gamma[B]}(U)+k(U)+\chi_1+\chi_2.
```

Consequently the ordinary cut after adjoining any cap on the six ports is

```math
d(U)=\delta_D(U)+k(U)
    =\delta_T(U)-2\chi_1\chi_2. \tag{XE1}
```

If $`U`$ is a singleton, $`\chi_1\chi_2=0`$ since $`C_1\ne C_2`$,
so $`d(U)=5`$. For every nonempty nonsingleton $`U\subseteq B`$,
the actual original graph has $`\delta_T(U)\ge8`$. Its only three-cut
is the cubic star, it has no four-cut, and every ordinary five-shore is
singleton. The
[original six-shore exclusion](GAMMA-BOUNDARY-RIGIDITY.md#4-original-six-shores-with-no-whole-mark)
excludes a six-shore containing no whole mark in this simple retained
source, while the
[original seven-shore theorem](ORIGINAL-SEVEN-SHORE-EXTENSION.md#5-an-original-seven-shore-contains-a-whole-marked-edge)
excludes a seven-shore without a whole mark. These are actual original
shores. Therefore

```math
d(U)=5\quad\text{for singletons},\qquad
d(U)\ge6\quad\text{for nonempty nonsingletons}. \tag{XE2}
```

The latter includes $`U=B`$, whose cut is exactly six. This is a
statement about the capped ordinary cut, not the internal cuts of $`D`$.

## 2. A uniform six-tuple would realize the missing boundary

Orient all six ports out of $`D`$. Suppose there is a nowhere-zero
assignment with the same port current $`s\in\{1,-1\}`$ at each port.
Delete the six formal ports and the wire $`C_1C_2`$. Replace that wire
by the two-edge path $`C_1-c-C_2`$ with the same oriented current;
its two contributions at $`c`$ cancel. Replace the four ports at
$`A_1,A_2,B_1,B_2`$ by the original edges to $`a,b`$.
Their currents from $`a,b`$ into $`B`$ are $`-s`$.

The remaining two removed ports, at $`p,q`$, give exposed divergence
$`-s`$ at those minority owners. This includes repeated owners: every
port incidence contributes separately, and every replaced incidence
cancels its former contribution. All other vertices of $`B`$ have
zero exposed divergence.

Choose any $`x\in\{1,-1\}`$ and assign the seven majority edges as follows:

```math
\begin{aligned}
u\to a=u\to b&=x,
\\ v\to a=v\to b&=-x,
\\ u\to c=v\to c&=s,
\\ u\to v&=x.
\end{aligned} \tag{XE3}
```

At $`a,b`$ the two internal contributions cancel, while the two
currents $`-s`$ into $`B`$ sum to $`s`$. At $`c`$, the currents into
$`u,v`$ sum to $`-2s=s`$, and the two wire-path currents cancel.
At $`u`$ the divergence is $`3x+s=s`$; at $`v`$ it is
$`-3x+s=s`$. Every used edge is nonzero.

This gives a $`\Gamma`$ flow for the missing boundary $`s\beta_M`$,
a contradiction. Thus $`D`$ has no uniform six-port extension.

## 3. Every two-star cap is admissible

Partition the six labelled ports into any two triples and attach
new cubic stars $`r,t`$, obtaining $`S`$. Its ordinary vertices
are all quintic by XE1, and the stars are nonadjacent.
The graph $`D`$ is connected: otherwise its at least two components
would have capped ordinary cuts at least five each, contradicting
$`d(B)=6`$.

A cut not separating $`r,t`$ is an ordinary cut $`d(U)`$, excepting
the trivial whole and empty cases, and has size at least five.
A separating shore $`U\cup\{r\}`$ has cut

```math
d(U)+3-2h, \tag{XE4}
```

where $`h\le3`$ counts the $`r`$ ports entering $`U`$. The extremes
$`U=\varnothing,B`$ give cubic stars. For proper nonempty $`U`$,
a cut of size at most two would require $`h=3`$ and $`d(U)\le5`$.
By XE2, $`U`$ is then a singleton of cut five. Its total port count
$`k=k(U)`$ is at least three. The nonempty opposite ordinary shore has

```math
d(B\setminus U)=d(U)+6-2k\le5.
```

XE2 forces it too to be a singleton, with $`k=3`$, contrary to
$`|B|\ge4`$. Hence $`S`$ is three-edge-connected, every three-cut
separates $`r,t`$, and every ordinary shore has cut at least five.
Repeated port owners cause no issue because $`h,k`$ count incidences.
In particular, no star can have all three ports at one owner here.

## 4. Exact measure and return to the original phase class

The complement of $`B`$ in $`T`$ is $`\{c_0\}\cup M`$.
It has six vertices and ten internal edges: the seven majority edges
and the three cubic spokes. Its boundary has size eight.
Writing $`\mu(B)=|B|+|E_T(B)|`$, we obtain

```math
\mu(B)=\mu(T)-24,\qquad
\mu(S)=\mu(B)+1+2+6=\mu(T)-15. \tag{XE5}
```

The added terms are the ordinary wire, two star vertices and six star
edges. The graph $`S`$ is admissible for $`H`$ with marks $`r,t`$,
so $`H`$-minimality supplies a nowhere-zero flow. Its cubic phases
cannot be equal: equal phases give a uniform six-port tuple, excluded
by Section 2. Thus every flow has opposite phases.

Apply the
[phase-return argument](CONNECTED-FOUR-CUBIC-ELIMINATION.md#3-normalize-all-ordinary-degrees-simultaneously),
with the
[saved fixed-phase cleanup](MARKED-CORE.md#a-fixed-star-cap-phase-reduces-to-a-nonadjacent-two-cubic-core).
Its actual hypotheses hold: two nonadjacent cubics, quintic ordinary
vertices, every three-cut separating the cubics and every ordinary
cut at least five. The ordinary set has at least four vertices,
so the empty-odd-survivor exception cannot occur. Adding two temporary
$`rt`$ edges gives global five-edge-connectivity. No degree
normalization is needed, since all ordinary degrees are already five.

The saved localization and cleanup return a member of the
[exact original minimum class](MARKED-CORE.md#a-least-phase--phase-core-has-no-nontrivial-five-cut)
of $`P`$, with measure at most

```math
\mu(S)=\mu(T)-15\lt\mu(P).
```

Its original size cap follows from this comparison. The five-unit
conversion tests fit with margin at least fifty, since
$`\mu(T)\le\mu(H)-40`$. This contradicts the minimum $`P`$.

Therefore $`K_2\vee\overline K_3`$ cannot occur as the majority graph
in the retained source. The
[cap-choice dichotomy](SIX-CUT-LABEL-PACKING-AND-CAP-CHOICE.md#7-the-cap-dichotomy)
now yields a forbidden fully partition-critical five-cubic path cap
with no cyclic cut of size at most seven. This neither gives a flow
of that cap nor bounds its order or closes an upstream gate.

The [seven-port minimum transfer](SEVEN-PORT-MINIMUM-TRANSFER.md)
provides a broader comparison class for subsequent reductions, allowing
repeated physical port owners. Its fixed-port contraction excludes every
$`K_4`$ in the retained exposed graph.

## Written-proof review

The coordinating and independent Mahler reviewers passed the complete
actual XE1–XE5 proof, including the original six- and seven-shore
dependencies, repeated-port cut calculation, explicit currents,
exact measure and return to the original phase minimum.
Both reviewers also passed the complete saved proof and all three
navigation diffs at the reviewed hashes. The final change records only
these completed reviews. Scoped Markdown, dependency targets, control
bytes, EOF and whitespace checks passed.
No numerical test, formal verification or conjecture resolution is claimed.
