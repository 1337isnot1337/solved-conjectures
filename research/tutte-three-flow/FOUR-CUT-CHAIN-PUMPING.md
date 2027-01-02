# Exact prefix replacement bounds the four-cut chain

The normalized response graph admits an explicit shortening operation:
two nested four-cut prefixes with the same boundary, marked-response and
cut-profile signature can be replaced by the smaller existing prefix.
The splice preserves all marked responses, the ordinary degrees and both
protected connectivity bounds, while decreasing the measure by at least
seven.

Repeated shortening gives an explicit bound on the number of four-cuts.
It does **not** bound the orders of the layers or the end pieces, nor
preserve the original seven-shore reconstruction.

## 1. The closed response class

Let $`\mathcal N`$ consist of finite loopless multigraphs with five distinct
designated vertices $`c,u,v,x,y`$ and oriented ordinary marks $`g=uv`$,
$`h=xy`$, satisfying:

* $`c`$ is cubic and every other vertex is quintic;
* the graph is three-edge-connected, with only its cubic-star three-cut;
* its normalized nowhere-zero $`\mathbf F_3`$ marked support is exactly
  $`\{(+,+),(+,-),(-,+)\}`$;
* the labelled auxiliary graphs
  $`G=K+cu+cv`$ and $`H=K-g-h+cu`$ have edge-connectivity at least five
  and four, respectively.

The [reconstructed normalization](TWO-WIRE-RESPONSE-NORMALIZATION.md)
produces a member below the original minimum $`T`$. Ordinary parallel edges
are permitted. The replacement below preserves the full signed
$`(b_c,g,h)`$ support, not flow counts.

By the [canonical-chain theorem](CANONICAL-FOUR-CUT-CHAIN.md), the
four-cut shores containing $`c`$ and omitting $`u`$, called prefixes here,
are nested. Their terminal membership is constant on at most four runs.
Set

```math
N_0=9^8\,5^4\,2^{48}\,7^{2048}.
```

Any member with more than $`4N_0`$ four-cuts has a strictly smaller member
of $`\mathcal N`$ obtained by the splice in Section 5. Iterating terminates
at a member with at most $`4N_0`$ four-cuts. This is a chain-length bound,
not a total-order bound.

## 2. Four-stub metadata, including repeated owners

For each prefix $`P`$, cut its four boundary edges into four inside stubs
and four complementary stubs. Order the paired slots $`1,2,3,4`$
arbitrarily once for this prefix. Orient boundary currents outward from
$`P`$.

Let $`M`$ be the subset of the permanent labels $`\{c,u,v,x,y\}`$ lying
in $`P`$. Comparisons are made only within one run, where $`M`$ is fixed.
Record two pieces of metadata:

* The owner of each inside and outside stub. Name a permanent owner by
  its label. Name other owners anonymously in order of first occurrence,
  separately on each side, using at most four anonymous names per side.
  Thus repeated owners are recorded on both sides. There are at most
  $`9^8`$ such lists.
* For each slot, record one of “unmarked”, $`+g,-g,+h,-h`$. The sign
  says whether the marked orientation agrees with the outward orientation.
  There are at most $`5^4`$ lists. Whether a mark lies wholly inside or
  outside is already determined by $`M`$.

Anonymous names record equality patterns; they do not identify actual
vertices at different cuts. The permanent vertices retain their identities.

## 3. Full boundary and marked flow relation

Let $`\mathcal B_4`$ be the nonzero four-tuples over $`\mathbf F_3`$
with sum zero. There are exactly six, each with two entries of each sign.
Record the relation

```math
\mathcal F_P\subseteq\mathcal B_4\times\{+1,-1\}^3.
```

An entry $`(a,b,g_0,h_0)`$ is present precisely when the fragment on $`P`$
with its four stubs has a nowhere-zero assignment conserving at every
vertex, with outward boundary tuple $`a`$, cubic phase $`b`$ at $`c`$,
and marked values $`g_0,h_0`$ wherever those marks lie inside. A crossing
mark imposes its value on its signed labelled stub. A wholly external
mark imposes no condition on the fragment.

There are at most $`2^{6\cdot8}=2^{48}`$ such relations. This retains every
balanced nonzero boundary state jointly with all three signed response
coordinates, not merely a projection onto the allowed normalized corners.

## 4. Truncated cut profile

For $`X\subseteq P`$, record:

* $`a(X)\in\{0,1\}^4`$, indicating whether each inside stub owner lies
  in $`X`$;
* $`q(X)\in\{0,1\}^5`$, the permanent-vertex memberships in $`X`$,
  with zero at labels outside $`P`$;
* two bits $`e(X),f(X)`$, indicating whether $`X`$ and $`P\setminus X`$,
  respectively, contain any nonpermanent vertex.

The last two bits distinguish empty/full shores and the exceptional
singleton $`\{c\}`$ or its complement when the fragments are glued.
For every index record

```math
\mathcal C_P(a,q,e,f)=
\min\left\{6,\ \min_{X:\,(a(X),q(X),e(X),f(X))=(a,q,e,f)}
                    \delta_{K[P]}(X)\right\}.
```

An empty inner family has recorded value six. Only internal edges of
$`K[P]`$ are counted. There are $`16\cdot32\cdot4=2048`$ indices,
with seven recorded values $`0,\ldots,6`$, so at most $`7^{2048}`$
profiles. Every value at most five is exact and attained. Six means
“at least six or unattainable”.

This threshold suffices even though $`H`$ deletes both marks. A cut
violating its lower bound four has base $`K`$ cut at most five. A cut
violating the lower bound five in $`G`$ has base cut at most four.
A forbidden cut of $`K`$ of size at most three also lies below the
retained threshold.

The signature consists of the two metadata lists, $`\mathcal F_P`$
and $`\mathcal C_P`$. For fixed $`M`$, there are at most $`N_0`$
signatures. Repeated owners may make indices unattainable; this is retained
whenever it could produce a low cut.

## 5. Concrete splice of equal signatures

Suppose $`P\subsetneq P'`$ lie in the same terminal-membership run and
have equal signatures under their chosen slot orders. Put
$`O=V(K)\setminus P'`$. Form $`K'`$ from the existing induced graphs
$`K[P]`$ and $`K[O]`$, matching inside slot $`i`$ of $`P`$ to outside
slot $`i`$ of $`P'`$. Discard $`P'\setminus P`$.

Every joining edge crosses the disjoint sets $`P,O`$, so no loop is
created. Each vertex regains exactly the incidences removed from its
fragment. Thus $`c`$ remains cubic and all other vertices quintic,
including repeated boundary owners.

All permanent vertices survive because the two prefixes have the same
$`M`$. Internal and external marks are retained in their fragments.
A crossing mark uses its labelled slot: the matching permanent owner
label preserves its inside endpoint, its outside endpoint remains in
$`O`$, and its orientation is prescribed by the signed tag. The same
ordinary disjoint marks $`g=uv,h=xy`$ survive.

This uses an existing graphical fragment. No representative-realizability
assumption is made.

## 6. Exact marked response in both directions

A flow of $`K`$ restricts to fragment flows on $`P'`$ and $`O`$, with
opposite boundary tuples in their outward conventions. Equality
$`\mathcal F_{P'}=\mathcal F_P`$ supplies a flow on $`P`$ with the
same boundary and $`(b_c,g,h)`$ values. Glue it to the unchanged outside
restriction. This gives a $`K'`$ flow with identical marked response.
The same equality gives the converse replacement and gluing.

Thus the full signed marked supports agree. This asserts neither equality
of flow counts nor preservation of arbitrary additional internal charges
or zero-valued marked edges.

## 7. Protected connectivities and the cubic-star exception

Consider a putative bad shore $`Y`$ of $`K'`$. Set
$`X=Y\cap P`$, $`Z=Y\cap O`$, and

```math
 d_{\mathrm{in}}=\delta_{K[P]}(X),\qquad
 d_{\mathrm{out}}=\delta_{K[O]}(Z).
```

If $`a`$ and $`a_{\mathrm{out}}`$ are the inside and outside owner
membership vectors, then

```math
\delta_{K'}(Y)=d_{\mathrm{in}}+d_{\mathrm{out}}
                +\mathop{\mathrm{Hamming}}(a,a_{\mathrm{out}}).
```

The permanent memberships determine whether each of $`g,h,cu,cv`$
crosses. Therefore

```math
\begin{aligned}
\delta_{G'}(Y)&=\delta_{K'}(Y)+j_{cu}+j_{cv},
\\ \delta_{H'}(Y)&=\delta_{K'}(Y)-j_g-j_h+j_{cu}.
\end{aligned}
```

If $`G'`$ has a cut at most four, $`H'`$ a cut at most three, or $`K'`$
a cut at most three other than a cubic star, its base cut is at most
five. In particular $`d_{\mathrm{in}}\le5`$. Equality of profiles
therefore supplies an actual $`X'\subseteq P'`$ with the same index
and internal cut at most $`d_{\mathrm{in}}`$.

The shore $`Y'=X'\cup Z`$ of $`K`$ has the same boundary crossing count
and permanent memberships. The two emptiness bits, together with unchanged
$`Z`$, preserve whether the whole shore is empty, full, $`\{c\}`$ or
its complement. Thus $`Y'`$ is a proper bad shore of the same required
kind, with no larger base cut and the same marked and temporary corrections.
This contradicts the corresponding original cut bound.

Consequently $`K'`$ has only its cubic-star three-cut, $`G'`$ is
five-edge-connected and $`H'`$ is four-edge-connected. The value six is
never used to assert existence of a minimizing shore. The new graph lies
in $`\mathcal N`$.

## 8. Strict descent and effective shortening

Both prefixes contain the unique cubic and have four boundary edges.
The degree sums give

```math
2|E_K(P)|=5|P|-6,\qquad 2|E_K(P')|=5|P'|-6.
```

Their positive order difference is even. The splice retains four joining
edges and the same exterior, so its exact measure decrease is

```math
\mu(K)-\mu(K')=\frac72\bigl(|P'|-|P|\bigr)\ge7.
```

If there are more than $`4N_0`$ four-cuts, one of the at most four
terminal-membership runs has more than $`N_0`$. Arbitrary fixed slot
orders still yield two equal signatures by the pigeonhole principle.
Their nested prefixes give the strict smaller member constructed above.

Every signature is effectively computable: exhaustive finite assignment
and shore searches suffice. Recompute the chain after each splice and
repeat whenever its length exceeds $`4N_0`$. The integer measure strictly
decreases, so this stops at a same-response member with at most $`4N_0`$
four-cuts. The number of cuts need not decrease at each individual splice.

## 9. Remaining scope

This is a closed reduction for ordinary degrees, the full signed marked
support, endpoint identities and protected connectivity. Existing prefixes
provide every replacement graph, so finite-state counting does not hide
a realizability assumption.

It bounds the number of interfaces and canonical layers. The orders of
those layers and the two end pieces remain unbounded by this argument.
The original $`T`$-bag history, seven incidence labels, private one-zero
witnesses and original-six-shore extension are not preserved. Neither
original-$`T`$ class membership nor a finite-core/order theorem follows.

## Written-proof review

On November 30, 2026, the coordinating researcher and the independent
five-flow researcher passed the complete actual scratch proof. They
checked signed port ownership, the cut threshold and sentinel, empty/star
exceptions, exact measure loss and recomputed-chain termination. Final
saved-file, README and navigation review also passed for both reviewers.
Scoped Markdown and whitespace checks passed. No numerical graph census
or formal verification is claimed.
