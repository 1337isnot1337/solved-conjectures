# Simultaneous normalization of an entire private-flow family

**Reviewed structural research, 2026-12-01.** In the original smallest
cubic nonflow, one can choose a private flow for every physical edge
so that every projective pencil spanned by two chosen flows has
connected bridgeless support after isolated vertices are deleted.
The proof maximizes the sum of all pairwise agreement scores and
compares two opposite component copies. This is a separate objective
from the [designated-pair maximum in PA](THREE-PRIVATE-FLOW-NORMALIZATION.md#1-the-actual-three-port-marginal-and-a-global-maximum).
Neither that maximum nor an original-order bound is inferred here.

The [homogeneous-row continuation](HOMOGENEOUS-PRIVATE-ROW-FOREST.md)
uses the actual private witnesses to prove that one-type vertices
induce a forest and number at most $`n/2+1`$. The remaining mixed
region and family rank are not bounded from above.

## 1. Physical source and the finite global objective

Let $`G`$ be the original smallest simple cubic nonflow in
[ZT's actual deletion setup](FULL-FOUR-PORT-RESPONSE.md#1-actual-source-and-deletion-guards),
with a fixed orientation of every physical edge. Work over
$`\mathbb F_5`$. For every $`a\in E(G)`$, let $`\Omega_a`$
be the nonempty finite set of conserved flows whose exact zero set
is $`\{a\}`$. Nonemptiness is the
[saved original-graph deletion and suppression return](FULL-FOUR-PORT-RESPONSE.md#5-every-physical-edge-is-essential-in-some-mixed-ratio-cover),
not an assumption about a smaller tensor representative. Write
$`m=|E(G)|`$ and $`n=|V(G)|`$.

For flows $`x,y`$, let $`M(x,y)`$ count vertices where their complete
outward three-entry rows are proportional by a nonzero scalar.
Each private flow has a nonzero row at every vertex, including its
two zero-edge endpoints. Distinct private zeros give distinct
projective flows. For distinct indices, proportionality at a zero
endpoint is impossible, so this convention agrees with PA's
all-three-entries-nonzero convention on every pair used below.

Choose one $`f_a\in\Omega_a`$ for every physical edge $`a`$,
maximizing the finite integer objective

```math
 \mathcal S(\mathcal F)
   =\sum_{\{a,b\}\in\binom{E(G)}2}M(f_a,f_b).
 \tag{GF1}
```

Existence uses only the finite nonempty product of the $`\Omega_a`$.
All comparisons keep each index and its literal unique zero fixed.
No independence of a marked triple is required. No designated pair
is claimed to attain PA's separate global maximum $`m_0`$.

## 2. The two private zeros lie in one support component

Fix distinct $`a,b`$ and $`r\in\mathbb F_5^\times`$. Put
$`h=f_a-rf_b`$. The physical edges $`a,b`$ both lie in the
nonzero spanning support of $`h`$. They lie in the same connected
component:

```math
 a,b\text{ belong to one edge-containing component of }
 \mathop{\rm supp}(f_a-rf_b).
 \tag{GF2}
```

Suppose instead that $`C`$ is the component containing $`a`$ but
not $`b`$. Every boundary edge of $`C`$ has $`h=0`$. Replace
$`f_a`$ by $`rf_b`$ on every original edge internal to $`C`$,
including any internal edge with $`h=0`$, and leave all other
edges unchanged. On the boundary the old and copied currents agree,
so every complete vertex row remains conserved. The only old zero
$`a`$ is removed. The copied row has no zero in $`C`$, because
$`b`$ and its endpoints belong to a different nonzero-support
component. Outside $`C`$, $`f_a`$ was already nonzero. This gives
a nowhere-zero flow on the original $`G`$, a contradiction. The
argument does not require $`a,b`$ to be disjoint.

Call this component the main component. Any other nontrivial
component $`C`$ avoids every endpoint of $`a,b`$, since both
edges themselves are in the main component. Both original flows
are therefore nonzero on every edge incident to $`C`$.

## 3. Symmetric copies cancel every third-witness contribution

Suppose such an off-main nontrivial component $`C`$ exists. Make
two separate candidate families, each compared with the same old
maximizing family:

```math
 \begin{aligned}
 A:&\quad f_a\gets rf_b\quad\text{on all original internal edges of }C,\qquad
 \\ B:&\quad f_b\gets r^{-1}f_a\quad\text{on all original internal edges of }C.
 \end{aligned}
 \tag{GF3}
```

All other indexed private flows stay fixed. Boundary agreement
proves conservation in both candidates. Their literal zeros remain
$`a,b`$, respectively, because $`C`$ avoids both zero endpoints
and the copied rows are nonzero there. Both candidates therefore
belong to the product used in GF1. Two incompatible changes have
not been combined into one candidate.

At $`v\in C`$, write $`I_v(x,y)`$ for the proportional-row
indicator and put $`I=I_v(f_a,f_b)`$. The pair $`\{a,b\}`$
gains $`1-I`$ in each candidate. For every third index
$`t\ne a,b`$, the candidate-$`A`$ change to $`\{a,t\}`$ is

```math
 I_v(f_b,f_t)-I_v(f_a,f_t),
```

and the candidate-$`B`$ change to $`\{b,t\}`$ is its negative.
Multiplication by $`r`$ or $`r^{-1}`$ does not change a
proportional-row indicator. All other pairs are unchanged. The same
formula holds at an endpoint of $`t`$: there $`f_t`$ has a zero
coordinate whereas $`f_a,f_b`$ do not, so both indicators are zero.
No endpoint correction has been omitted. Consequently the two
total objective changes satisfy

```math
 \Delta_A\mathcal S+\Delta_B\mathcal S
  =2\bigl|\{v\in C:f_a(v),f_b(v)
                   \text{ are not proportional}\}\bigr|.
 \tag{GF4}
```

Every vertex outside $`C`$ has its complete rows unchanged. GF4
therefore counts the exact full objective, with every physical row
and every third private witness retained.

The right side is strictly positive. Since $`G`$ is connected and
$`C`$ proper, choose an actual boundary edge at $`v\in C`$.
Its $`h`$-current is zero, while at least one other incident
$`h`$-current is nonzero because $`v`$ lies in a nontrivial
$`h`$ component. If $`f_a(v)=sf_b(v)`$, the nonzero
$`f_b`$-current on the boundary forces $`s=r`$; the whole
$`h`$ row at $`v`$ would then be zero, a contradiction. This
literal boundary vertex is counted in GF4.

Maximality of GF1 makes both $`\Delta_A\mathcal S`$ and
$`\Delta_B\mathcal S`$ nonpositive. GF4 contradicts this.
There is no off-main nontrivial component.

## 4. The simultaneous conclusion and exact local score

For this single maximizing family, every distinct physical $`a,b`$
and every $`r\in\mathbb F_5^\times`$ satisfy

```math
 \begin{gathered}
 \mathop{\rm supp}(f_a-rf_b)
 \text{ has exactly one edge-containing component},
 \\ \text{and this component contains both }a\text{ and }b.
 \end{gathered}
 \tag{GF5}
```

The component is bridgeless: a bridge in the support of a conserved
flow would have nonzero current equal to a signed shore sum of zero.
Isolated vertices in the spanning support remain allowed. Each
$`f_a`$ itself also has connected bridgeless nonzero support,
since $`G-a`$ is connected and $`f_a`$ is conserved and nonzero
on every remaining edge. Thus every projective two-dimensional
pencil spanned by two members of the family is simultaneously
normalized. Different pencils may intersect; no independence among
different $`f_a`$ is inferred.

There is an exact local form of the optimized score. At a cubic
vertex $`v`$, the private flows indexed by its three incident
edges have different zero coordinates. Each is a singleton
proportional-row class and none is proportional to a row with all
three coordinates nonzero. The other $`m-3`$ rows each have three
nonzero entries summing to zero in $`\mathbb F_5`$. Such a row
has exactly two equal entries and the third is minus twice that
entry. After nonzero rescaling, its minority position is one of
the three physical incidences. These are exactly three projective
classes. Let $`k_1(v),k_2(v),k_3(v)`$ count them. Then

```math
 \begin{gathered}
 k_1(v)+k_2(v)+k_3(v)=m-3,
 \\ \mathcal S(\mathcal F)
   =\sum_v\sum_{j=1}^3\binom{k_j(v)}2
   =\frac12\sum_v\bigl[k_1(v)^2+k_2(v)^2+k_3(v)^2-(m-3)\bigr].
 \end{gathered}
 \tag{GF6}
```

The minority classification refers to the three literal incident
edges; no endpoint choice or scalar is forgotten. To check the
finite-field assertion, scale one entry to $`1`$. The nonzero
second entry is $`1,2,3`$ or $`4`$. The last choice makes the
third entry zero and is excluded; each other choice gives exactly
two equal entries.

## 5. Scope and written-proof review

The family matrix, with rows indexed by original edges and columns
by private-flow indices, has zero diagonal and no other zero
entries. Every column belongs to the actual cycle space. Its rank
may grow with $`G`$; GF5 bounds neither that rank, the number of
columns nor graph order. No generic finite-field minimum-rank
assertion is used.

GF6 records the global convex score underlying the symmetric
exchange. The theorem forces GF5 for all chosen physical private
witnesses together. It does not guarantee a further improvement
or a reduction to a smaller ordinary graph. Combinations of three
or more chosen private flows have not been normalized. The earlier
PA objectives and numerical bounds, and the separate GI12 primary
minimum, are not transferred to this new maximum.

The author derived and read the complete GF1–GF6 proof. The
coordinating and three-flow reviewers independently read the entire
off-file proof at SHA-256
`2cb81e5b18c00314eec112042c7a3360255ddac7fd8b4f083d1ab1375f395c9d`
and passed. The three-flow reviewer reopened the saved ZT deletion
and private-witness passages; the coordinating review used that
already reviewed source without repeating its entire proof.
Both checked the two actual candidates, cancellation of every
third-flow contribution, endpoint rows and boundary strictness.
The author read the entire saved proof and both navigation diffs.
Scoped Markdown, repair idempotence, all three proof targets,
inline delimiters, control bytes, EOF and whitespace checks passed.
The coordinating and three-flow reviewers each read the entire saved
proof and both navigation diffs and passed. The three-flow reviewer
also verified all three exact file hashes and proof targets. No new
external theorem, numerical test or Lean formalization is claimed.
