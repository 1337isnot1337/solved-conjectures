# The original marked minimum bounds both cyclic-six chains

In the retained conditional seven-owner class, each of the
[two cyclic-six chains](FIVE-CUBIC-SIX-CUT-CHAINS.md#2-cyclic-six-cuts-have-exactly-two-locations)
has at most

```math
M_0=16^{16}\cdot5^8\cdot2^{688}\cdot6^{\,2^{18}} \tag{TP1}
```

members. Thus any fixed forbidden path cap has at most $`2M_0`$
cyclic six-cuts. The proof replaces a larger prefix by an existing
smaller prefix with the same exact marked response and low-cut profile.
It returns directly to the original $`T`$ minimum.

This bounds chain lengths, not the orders of their layers or remaining
regions. It retains the
[original conditional gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates).
The [cap choice](FIVE-CUBIC-SIX-CUT-CHAINS.md#7-a-cap-choice-avoids-every-cyclic-six-cut)
can avoid these chains for a selected representative; the present bound
also applies to arbitrary cap choices in the retained source.

## 1. Source class and actual interfaces

Use the exact [original minimum class](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate).
The graph $`T`$ is loopless and three-edge-connected, has one cubic vertex $`c_0`$ and all
other vertices quintic, has only its cubic-star three-cut and no
four-cut, and has two distinct oriented ordinary marks $`g_0,h_0`$.
Its normalized nowhere-zero support is exactly
$`(++),(+-),(-+)`$, and $`\mu(T)\le\mu(P)-6`$.
This minimum permits parallel edges and shared marked endpoints.
In the [retained rigid source](GAMMA-BOUNDARY-RIGIDITY.md), the seven
exposed owners $`W`$ are actually distinct.

Put $`\Gamma=T-c_0-g_0-h_0`$. Fix one of its five-shore chains.
Every member $`U`$ has $`U\cap W=A`$ for the same three-owner set.
Let $`i(A)`$ count whole marked edges with both ends in $`A`$.
The disjoint marked owners give $`i(A)\in\{0,1\}`$. Restoring the
deleted incidences gives the actual $`T`$ interface size

```math
k=\delta_T(U)=5+3-2i(A)\in\{6,8\}. \tag{TP2}
```

This size is constant on the chain. Every vertex of $`T[U]`$ is
quintic in $`T`$, and $`c_0`$ lies outside. The eight permanent
labels $`\mathcal M=\{c_0\}\cup W`$ have fixed prefix membership.
The marks' internal, external or crossing status is therefore fixed.
The argument uses actual $`T`$ fragments, including any internal
whole mark; it does not pretend that deleted marks survive in a
$`\Gamma`$ interface.

## 2. Stub owners and marked identities

Order the $`k`$ actual boundary edges of each prefix arbitrarily and
cut them into inside and outside stubs. Orient current out of the prefix.
Record both stub-owner lists. A permanent owner uses its label in
$`\mathcal M`$; other owners use at most $`k`$ anonymous names on
each side, in first-occurrence order. There are at most

```math
(8+k)^{2k}\le16^{16}
```

such lists. Repeated owners are recorded without identifying anonymous
vertices belonging to different interfaces.

Each slot has one of the five tags
$`\text{unmarked},+g_0,-g_0,+h_0,-h_0`$.
Its sign compares the marked orientation with the outward direction,
giving at most $`5^8`$ tag lists. A cubic spoke is unmarked, but its
permanent outside owner $`c_0`$ is recorded. Internal and external
marks stay as actual edges of their fragments.

## 3. The full joint response relation

Let $`\mathcal B_k`$ be the nonzero $`\mathbb F_3`$ tuples of length
$`k`$ and total zero. Its sizes for $`k=6,8`$ are respectively
$`22,86`$: the possible positive-entry counts are $`0,3,6`$ and
$`1,4,7`$. Record the exact relation

```math
\mathcal R_U\subseteq\mathcal B_k\times\{+1,-1\}^3. \tag{TP3}
```

An entry $`(\alpha,b,g,h)`$ means that the fragment with stubs has a
nowhere-zero assignment conserving at every old vertex, with boundary
tuple $`\alpha`$ and the specified values on internal marks.
A crossing mark agrees with its signed slot. Wholly external marks and
the external cubic phase $`b`$ impose no fragment condition; retaining
those coordinates is harmless. The relation has at most $`86\cdot8=688`$
possible entries and at most $`2^{688}`$ possible values.

This records the joint marked support rather than independent marginal
supports. It does not assert preservation of every arbitrary charge on
$`W`$.

## 4. The cut profile and its sentinel

For $`X\subseteq U`$, record the $`k`$ bits $`a(X)`$ specifying
which inside stub owners belong to $`X`$, the eight permanent-label
membership bits $`q(X)`$, and two bits $`e(X),f(X)`$ saying whether
$`X`$ and $`U\setminus X`$ respectively contain any nonpermanent
vertex. For every index record

```math
C_U(a,q,e,f)=
\min\left\{5,\ \min_{\substack{X\subseteq U
                     \\ X\text{ has index }(a,q,e,f)}}
                   \delta_{T[U]}(X)\right\}. \tag{TP4}
```

An unattainable index also records five. There are at most
$`2^8\cdot2^8\cdot4=2^{18}`$ indices and six possible values at each,
giving at most $`6^{\,2^{18}}`$ profiles. Values at most four are
exact and attained. The value five means either at least five or
unattainable.

The two nonpermanent bits, together with the named memberships,
distinguish empty and full shores, the singleton cubic and its
complement after gluing. Here $`c_0`$ itself lies outside the prefix.
The complete signature comprises both owner lists, signed slot tags,
$`\mathcal R_U`$ and $`C_U`$. For the fixed chain there are at most
$`M_0`$ signatures. No abstract realizability is assumed: the smaller
existing prefix will be the replacement.

## 5. Literal splice and degree preservation

Suppose $`U\subsetneq V`$ have equal signatures in the chosen slot
orders. Put $`O=V(T)\setminus V`$. Form $`T'`$ from the disjoint
actual induced fragments $`T[U]`$ and $`T[O]`$ by joining inside
slot $`j`$ of $`U`$ to outside slot $`j`$ of $`V`$, for
$`j=1,\ldots,k`$. Remove $`V\setminus U`$.

No joining edge is a loop because its two fragments are disjoint.
Every surviving vertex regains its original number of incidences.
The cubic and quintic degrees are therefore unchanged. Any parallel
joining edges are allowed in the actual minimum class.

Every permanent label survives: those in $`V`$ are exactly those in
$`U`$. Internal and external marks remain actual edges of the retained
fragments. A crossing mark uses its signed slot, whose permanent inside
owner has the same label at both prefixes, while its outside owner stays
in $`O`$. Thus the two marked identities, endpoints and orientations
survive; they remain distinct, nonloop ordinary edges.

## 6. Exact support survives in both directions

A flow of $`T`$ restricts to fragment flows on $`V`$ and $`O`$
with opposite outward boundary tuples. Equality
$`\mathcal R_U=\mathcal R_V`$ supplies a flow on $`U`$ with the
same tuple and signed marked coordinates. Gluing gives a flow of $`T'`$
with the same cubic phase and marked values. The reverse use of this
relation gives a $`T`$ flow from any $`T'`$ flow. Hence the full
signed support, including the three normalized corners, agrees exactly.

## 7. Every forbidden low cut would pull back

Suppose $`Y`$ is a nonempty proper shore of $`T'`$ with cut at most
four, other than the cubic singleton or its complement. Put
$`X=Y\cap U`$, $`Z=Y\cap O`$. If $`a,a_{\mathrm{out}}`$ are
their boundary-owner membership bits, then

```math
\delta_{T'}(Y)=\delta_{T[U]}(X)+\delta_{T[O]}(Z)
                  +\mathop{\mathrm{Ham}}(a,a_{\mathrm{out}}). \tag{TP5}
```

The first term is at most four. Equality of the profiles supplies an
actual $`X'\subseteq V`$ with the same index and internal cut at
most that term. Its recorded minimum is at most four, so the sentinel
five is never used to assert existence.

The shore $`Y'=X'\cup Z`$ of $`T`$ has the same crossing count,
permanent memberships and nonpermanent-emptiness flags, and no larger
cut. Those flags preserve whether the global shore is empty, full,
the cubic singleton or its complement. Thus $`Y'`$ would be a
forbidden low cut of $`T`$. This contradiction also excludes a zero
cut. Consequently $`T'`$ is three-edge-connected, has only its
cubic-star three-cut and has no four-cut.

## 8. Exact strict decrease in the original minimum

Degree sums with the common boundary size $`k`$ give

```math
2|E_T(U)|=5|U|-k,\qquad 2|E_T(V)|=5|V|-k.
```

The positive order difference is even. The exterior and number of joining
edges stay unchanged, so

```math
\mu(T)-\mu(T')=\frac72(|V|-|U|)\ge7. \tag{TP6}
```

The previous sections put $`T'`$ in the exact original $`T`$ class
at smaller measure; its upper cap $`\mu(P)-6`$ is inherited.
This contradicts minimality. No support-restoration test or new $`H`$
budget is needed because support was preserved in both directions.

Thus no two chain members have equal signatures. Each chain has at most
$`M_0`$ members, and the disjoint classification gives at most
$`2M_0`$ cyclic six-cuts. This applies directly to the original minimum,
without strict-$`N`$ entry or transport of a fused response.

The signatures can be computed by finite assignment and shore searches;
no enumeration is needed for the proof of their count. This does not bound
an individual layer, either endpiece or the central region. The splice is
proved for the original marked response class, not for every arbitrary
seven-terminal charge or the whole reconstruction history after replacement.

## Written-proof review

The coordinating and independent five-flow reviewers passed the complete
actual TP1–TP6 draft. Both reopened the exact original minimum class and
checked the restored marked interfaces, ownership/sign data, full joint
support, attained low-cut profiles and empty/star flags, permitted parallel
edges and exact measure decrease. Both reviewers also passed the complete
actual saved proof and navigation at the reviewed hashes. The final changes
record these completed reviews and explicitly restate the input's
three-edge-connectivity. No numerical test, formal verification or
core-order bound is claimed.
