# Six supported boundary vertices force a neutral bundle and at most four interfaces

In the six-support branch of the [rebuilt least normalized core](LEAST-NORMALIZED-CRITICAL-REBUILD.md),
the boundary signs are three plus and three minus. Its cubic closure may
be chosen with an induced five-vertex path and ordinary degrees at least
five. More directly, the exceptional original preimage is a pair joined
by three parallel edges. An exact, equal-measure rewrite of this bundle
gives another least normalized core with at most four four-cut interfaces.

This is not a strict descent or an exclusion of the branch. The orders
of the layers and endpieces remain unbounded by this argument.

## 1. Saturation fixes the six boundary signs

Use the notation of [Sections 7–10 of the rebuild](LEAST-NORMALIZED-CRITICAL-REBUILD.md#8-a-cubic-closure-with-one-explicitly-charged-exception).
Suppose its parameters are $`(a,b)=(1,6)`$. The incidence inequality
forces $`e=1`$. The sole old cubic of the initial closure comes from a
supported degree-two vertex $`w`$ of $`Q_*`$, whose original preimage
$`S\subset V(K)\setminus\{c\}`$ satisfies

```math
\delta_K(S)=4,\qquad k_w=2,\qquad u\in S.
```

The lower charge $`2a+b-e=7`$ uses all seven deleted incidences.
Every other supported vertex uses one incidence, and every unsupported
vertex uses none. No deleted marked edge is internal to a quotient bag:
its two incidences would then be absent from the crossing count seven.

Let $`j_g,j_h`$ indicate crossing of the two marks. The low auxiliary gives

```math
4\le\delta_{K-g-h+cu}(S)=4-j_g-j_h+1,
\qquad j_g+j_h\le1.
```

Normalize the three removed cubic-spoke values at their ordinary ends
to plus one. Each removed marked edge contributes one plus and one minus,
regardless of its reference orientation. Thus the seven labels comprise
five plus and two minus, with both minus labels from marks. The two labels
crossing $`S`$ have the same sign, because their sum is the nonzero boundary
at $`w`$. They cannot both be minus: $`S`$ crosses at most one mark.
They are both plus.

Their sum in $`\mathbf F_3`$ is minus. Combining that pair leaves three
plus and three minus supported boundary entries. The global negation in
the definition of $`\beta_*`$ preserves this balance. In particular, the
uniform six-port boundary type is excluded.

Choose the six-port cubic tree as a four-vertex path. Its endpoints have
opposite phases and two available ports each. Attach $`w`$ to the endpoint
with its required sign; the other five prescribed signs fill the remaining
ports. The old cubic $`w`$ extends this path, so the five cubics induce
exactly $`P_5`$.

Every ordinary vertex of this initial closure has degree at least five.
The unique cut-four preimage is already used by $`w`$. At every other
supported vertex its one deletion is replaced by one attachment; an
unsupported vertex has neither. Its degree is therefore its old preimage
cut, at least five. The measure satisfies

```math
\mu(J)=\mu(Q_*)+13\le\mu(K)+7\le\mu(T)+6.
```

This establishes a choice of initial closure, not its full criticality.
A later infeasibility-preserving identification may still lose a cubic.

## 2. The exceptional preimage is exactly a triple-edge bundle

Since $`u\in S`$ and $`g=uv`$ cannot be internal to this bag, $`g`$
crosses $`S`$. The preceding auxiliary inequality forces $`h`$ not to
cross, and saturation forbids it from being internal. Hence

```math
S\cap M=\{u\},\qquad M=\{u,v,x,y\}.
```

The two deleted incidences at $`S`$ are precisely the $`u`$-incidence
of $`g`$ and one cubic spoke. The [composite-bag bound](LEAST-NORMALIZED-CRITICAL-REBUILD.md#5-full-partition-criticalization-costs-at-most-four-identifications)
allows at most one original vertex outside $`M`$ in an infeasible bag.
Thus $`|S|\le2`$. A singleton ordinary vertex has cut five, so
$`S=\{u,a\}`$ for one ordinary $`a\notin M`$. Both are quintic, giving

```math
4=5+5-2e_K(u,a),\qquad e_K(u,a)=3.
```

The four external incidences of this bundle are $`g`$, one cubic spoke
and two other edges. Neither of the other edges is a cubic spoke or a
mark. Their exterior owners may coincide. This is forced by the retained
bag and incidence data; it is not a description of arbitrary four-shores.

## 3. A full-response equal-measure rewrite

Contract $`u,a`$ to a quartic $`q`$ and discard the three loops. Call
the result $`K_0`$, and move the marked endpoint and temporary $`cu`$
incidence to $`q`$. Every old flow restricts. Conversely, any balanced
nonzero four-port tuple extends over the three connectors, because three
nonzero field values realize every possible sum:

```math
1+1+1=0,\qquad1+1-1=1,\qquad1-1-1=-1
\quad\text{in }\mathbf F_3.
```

Conservation at the second vertex follows from total balance. This proves
equality of the entire boundary support, and the measure drops by four.
All quotient cuts pull back, so

```math
\lambda(K_0+cq+cv)\ge5,
\qquad\lambda(K_0-g-h+cq)\ge4.
```

The only three-cut remains the cubic star. There is exactly one ordinary
$`cq`$ edge, from the retained spoke; it is distinct from the temporary
auxiliary incidence.

Replace $`q`$ by two quintics $`u',a'`$, joined by three parallel
connectors. Put $`g`$ and the ordinary cubic spoke at $`u'`$, and the
other two external legs at $`a'`$. Move the temporary incidence to
$`cu'`$, leaving $`cv`$ unchanged. Denote the graph by $`K'`$.
The same connector identity preserves the full response, and
$`\mu(K')=\mu(K)`$. Now $`c,u'`$ are adjacent.

For the high auxiliary the detached count is three: the mark, the
ordinary spoke and the temporary incidence. For the low auxiliary it is
two: the ordinary spoke and the temporary incidence. A mixed shore
$`U\cup\{u'\}`$, with $`a'`$ outside, therefore has cut

```math
\delta_{\rm old}(U)+a_i+3-2h_i,
\qquad0\le h_i\le a_i,
\qquad(a_{\mathrm{high}},a_{\mathrm{low}})=(3,2).
```

For nonempty proper old survivor shores this is at least the old high
cut, and at least the old low cut plus one. The extreme shores give new
high degrees six and five, and low degrees five and five. Unmixed cuts
pull back. Both strong auxiliary bounds survive.

In the ordinary graph the detached count is two, so proper mixed cuts
are at least $`\delta_{K_0}(U)+1\ge4`$; the new vertex stars have size
five. The only three-cut is again the cubic star. The four marked
endpoints remain distinct, and the exact normalized response is unchanged.
Thus $`K'\in\mathcal N`$, at equal measure. It is still a least member.

## 4. At most four interfaces in the entire chain

Minimality and the [strict six-shore reduction](TERMINAL-FREE-SHORE-CLEANUP.md#4-remove-the-six-shore-and-restore-the-full-response)
exclude terminal-free six-shores in $`K'`$. This uses the new least
normalized class, not original-$`T`$ preimages.

Orient every four-shore toward $`u'`$ and away from $`c`$. The
[canonical chain and overlap theorem](CANONICAL-FOUR-CUT-CHAIN.md#2-connected-layers-of-boundary-six-or-eight)
applies. The physical edge $`cu'`$ crosses every interface. For two
distinct nested shores $`X\subsetneq Y`$, it is the only edge from
$`X`$ to the exterior of $`Y`$, so

```math
\delta_{K'}(Y\setminus X)=8-2=6.
```

Equal memberships of $`v,x,y`$ would make this nonempty difference
terminal-free, which is impossible. Thus each membership pattern occurs
at most once.

The bundle $`S_0=\{u',a'\}`$ is the least four-shore, with pattern
$`000`$: its only smaller nonempty $`u'`$-shore is the singleton of
degree five. Another interface crossing $`g`$ would share both
$`cu'`$ and $`g`$ with this one, contradicting overlap at most one.
All later patterns have $`v=1`$. Therefore the chain is a subsequence of

```math
000,\quad100,\quad101,\quad111,
```

or of the list interchanging $`x,y`$. There are at most four interfaces.
Every layer is connected, has even order and boundary six, and contains
at least one of $`v,x,y`$. No bound on its order or on either endpiece
follows here. The rewrite itself gives no strict descent or secondary
potential.

The [critical-fusion continuation](SIX-SUPPORT-CRITICAL-FUSION.md) restricts
the two neighbor boundary signs and proves that any proper criticalization
of the chosen initial path can fuse only its central cubic with an
ordinary old vertex. The initial critical five-cubic path and that central
two-pair quotient remain unresolved.

## Written-proof review

The coordinating and independent five-flow researchers passed the actual
six-support sign proof. The coordinating and five-flow reviewers also
read and passed the full actual neutral-bundle proof and its separate
four-interface addition, including the saved bag, auxiliary-cut and chain
dependencies. Both then read and passed the complete saved proof, README
summary and dependency navigation in the actual integrated files.
No enumeration, numerical test, formal verification or global order
theorem is claimed.
