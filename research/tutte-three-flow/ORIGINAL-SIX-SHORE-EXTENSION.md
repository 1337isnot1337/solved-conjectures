# Every balanced nonzero six-boundary extends on an original ordinary shore

Every prescribed balanced nonzero six-edge boundary extends across a proper
ordinary shore of the **original** minimum $`T`$. Criticalization with six
retained incidences would otherwise produce a connected four-cubic closure,
already excluded by the saved normalization and tame-canvas argument.
This statement concerns the original reference graph; it is not asserted
for later normalized descendants permitting four-cuts.
The [seven-boundary continuation](ORIGINAL-SEVEN-SHORE-EXTENSION.md) now
proves full support for proper ordinary seven-shores of that same original
graph and forces each to contain a whole marked edge. Internally deleted
marks and arbitrary normalized descendants remain outside that statement.

Use the [separate original minima](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate)
and the [original five-cut theorem](THREE-CORNER-FIVE-CUTS.md).

## 1. Statement

Let S be a proper ordinary shore of the original T with $`\delta_T(S)=6`$.
Assign nonzero $`\mathbf F_3`$ values to its six boundary incidences, with sum zero
in the outward convention. Then those values extend to a nowhere-zero
flow on every internal edge of T[S]. Repeated boundary endpoints are
allowed in the assertion.

Assume an assignment fails and put $`\Gamma=T[S]`$. This graph is connected:
two components would each have original ordinary cut at least five,
contrary to the total six incidences. It is bridgeless: a bridge between
parts X,Y would give $`\delta_T(X)+\delta_T(Y)=6+2\lt10`$.

Criticalize the failed boundary problem by arbitrary vertex identifications,
discarding loops and summing boundary charges, to get a fully
partition-critical quotient $`(Q,\beta)`$. Retain all six original incidence
labels and their preimages. The quotient is simple, and has private
one-zero witnesses, by the saved full-criticality arguments. Its measure is

```math
\mu(Q)\le\mu(T)-m(S^c)-6\le\mu(T)-7.
```

Here $`m(X)=|X|+|E_T(X)|`$. For disjoint proper quotient shores with original
preimages $`U_i`$ and incidence counts $`k_i`$, the same exact cut identity gives

```math
\delta_Q(U_i)=\delta_T(U_i)-k_i,\qquad \sum_i k_i\le6.
```

The threshold is five for a singleton preimage and six otherwise.

## 2. Six incidences force six distinct support vertices

The [saved zero-boundary and two-support exclusions](GLOBAL-SINGLE-ZERO.md#at-least-three-boundary-entries-remain-nonzero) use only full
criticality, bridgelessness, singleton deficit at most seven and the
strict H budget. They apply here with the stronger bound six. Thus
$`3\le b=|\mathop{\mathrm{supp}}\beta|\le6`$. A degree-two vertex has nonzero boundary, by its
private one-zero witness.

Let a count the zero-boundary cubic vertices plus all degree-two vertices.
Attach the cubic tree realizing the b prescribed nonzero charges and
criticalize the resulting zero-boundary nonflow graph. No infeasible bag
can contain two old Q vertices. Tree-only and one-old-vertex bag degrees
are precisely those in the [saved cubic-closure argument](SEVEN-SHORE-CRITICAL-DESCENT.md#2-criticalization-and-closure-need-only-the-retained-data), so the number
of final cubics is at most $`a+b-2`$. The original H minimum forces at least
four cubics. Hence $`a+b\ge6`$.

Each supported vertex consumes at least one original incidence, a
zero-boundary cubic at least two, and a supported degree-two vertex at
least three. Therefore

```math
2a+b\le6,\qquad a+b\ge6\quad\Longrightarrow\quad a=0,\ b=6.
```

All six original incidences consequently have distinct quotient endpoints,
one at each supported vertex; every other vertex has no incidence. The
old degree after attaching the closure tree is exactly its original
preimage cut $`\delta_T(U)`$, and is at least five. There are no quartics and
no old cubic candidates.

## 3. The connected four-cubic contradiction

The six signs are either three of each sign or all equal. Their cubic
closure tree can be chosen as $`P_4`$ in the first case and $`K_{1,3}`$ in the second.
It has exactly four cubic vertices and measure cost thirteen.

There can be no further infeasibility-preserving identification: a bag
containing two old vertices is forbidden by Q criticality, and any other
nontrivial identification loses at least one of the four tree cubics
without creating a new cubic. A fully critical nonflow quotient with at
most three cubics would contradict the original H minimum. Thus the
uncontracted closure J itself is fully partition-critical, and

```math
\mu(J)=\mu(Q)+13\le\mu(T)+6.
```

Its four cubics induce the connected tree. The [arbitrary-degree critical separator argument](CUBIC-FRAME-SEPARATORS.md#1-setup-and-two-connectivity) makes J three-vertex-connected: each nontrivial
two-separator piece would require two internal cubics, the separator poles
are noncubic, and a connected cubic tree cannot split between such pieces.
The [saved arbitrary-degree low-cut theorem](LOW-CUT-STRUCTURE.md) applies in this H margin.
Every four-cut therefore has a quartic-singleton or adjacent-cubic-pair
shore, and every cubic-free five-shore is a quintic singleton. Here the
quartic alternative is absent. The ordinary remainder has at least six
vertices, since all six supported Q vertices are distinct and ordinary.

These are the exact hypotheses used in Sections 2–5 of the [connected-four-cubic proof](CONNECTED-FOUR-CUBIC-ELIMINATION.md#2-every-two-star-replacement-is-admissible). Its measure requirement is
$`\mu(J)\le \mu(T)+7`$, so the bound above is stronger. The $`P_4`$ argument returns an equal-phase
two-cubic graph to the smaller original P class, a contradiction. In the
claw case that same normalization forces every ordinary degree to be even;
the fixed uniform preflow then gives a tame critical canvas of tip degree
six. The already source-checked Theorem 1.15 forces every non-tip degree
to be four. This contradicts the ordinary degree lower bound five here.

Thus neither sign type can fail, proving Section 1. No new density or
tame-canvas assertion is used beyond the exact saved application.

## 4. A consequence inside an actual seven-shore quotient

Let Q now be the fully boundary-critical quotient of an original
seven-shore Z, as in the [two-pair construction](TWO-PAIR-RESPONSE-DESCENT.md#1-exact-placement-and-the-eight-attachments). If a proper
quotient shore U has original preimage X with $`\delta_T(X)=6`$, then U is a
singleton.

Otherwise identify all vertices of U. Full partition criticality supplies
a boundary-feasible nowhere-zero flow on that quotient. Its values on the
crossing Q edges, together with the retained nonzero original Z-boundary
incidences lying in X, form a balanced six-tuple on the original T-shore X.
The balance is exactly conservation at the identified quotient vertex.
Section 1 extends this tuple through T[X]. Push this internal flow forward
to the old Q bags, deleting their internal loops. Every retained Q edge
is still nonzero, so it glues to the outside quotient flow and makes Q
feasible, a contradiction.

This assertion concerns original T preimages. It is not a claim that an
arbitrary normalized four-shore has full support.

## Verification and scope

On November 30, 2026, the coordinating and independent five-flow reviewers
both passed the complete actual draft proofs and their stated dependencies.
Both reviewers also passed the exact integrated package and README,
including the local dependency links and the remaining four-cut scope. This is a partial
structural result toward the original three-flow conjecture; no finite-order
bound, full nonvanishing theorem or Lean verification is claimed. Scoped
Markdown, local target/anchor and whitespace checks passed on the integrated
package; no numerical or formal proof check was run.
