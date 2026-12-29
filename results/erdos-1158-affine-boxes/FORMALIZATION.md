# Lean formalization of the affine box obstructions

The module `Conjectures.Erdos1158AffineBoxes` formalizes part of the [rank theorem](paired.md), the odd half of the three-part theorem and the rectangle test in [the landing page](README.md). This result has no single `PROOF.md`: the written proofs are in [the landing page](README.md), [paired.md](paired.md), [seven.md](seven.md), [classification.md](classification.md) and [skew.md](skew.md). It works over an arbitrary finite field `k` of order $q$. It does **not** cover every case of the written results. The coverage section below lists exactly what is proved. The proofs use no `sorry`, custom axiom or native computation. Each printed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/Erdos1158AffineBoxes.lean)

## Definitions

* `HasBox4 rel` and `HasBox3 rel` state that the relation has a box. A box has two distinct vertices in each part, and every combination of them is related (sixteen quadruples or eight triples).
* `pairedRel A B E F` is the paired construction (P). A vertex of part $i$ is a pair $(x_i,w_i)\in X_i\times k$. A quadruple is an edge when $\langle A(x_1,x_2),B(x_3,x_4)\rangle+E(x_1,x_2)+F(x_3,x_4)+w_1+w_2+w_3+w_4=0$. The two dual $d$-dimensional spaces are modelled as `Fin d → k` with the dot product. Over a field this pairing is a perfect pairing, so nothing is lost.
* `tableRel T` is the table construction $M+w_1+w_2+w_3+w_4=0$ for an arbitrary table `T : X1 → X2 → X3 → X4 → k`.
* `centered12 T p0 z0`, `centered13` and `centered14` are the centered matrices $M(p,z)-M(p,z_0)-M(p_0,z)+M(p_0,z_0)$ across the three splits into two pairs. `Matrix.rank` is Mathlib's rank.
* `threeRel A E` is construction (1). Its parts are `(Fin d → k) × k`, `R × k` and `C × k`, with `A : R → C → Module.Dual k (Fin d → k)`, so the first vector acts by a genuine linear functional. `threeRelDot` is the same construction with functionals written as vectors, and `threeRel_eq_dot` proves the two relations equal after `dualVec` converts each functional to its representing vector.
* `HasBox3Over rel r s c c'` says that `rel` has a box whose two second-part vertices have labels $r,s$ and whose two third-part vertices have labels $c,c'$. When $r\ne s$ and $c\ne c'$ this is exactly a box over these rows and columns (`hasBox3_of_over`).

## Main theorems

**Lean excerpt**

```lean
theorem paired_hasBox_of_eight_le (hd : 8 ≤ d) (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k) (F : X3 → X4 → k) :
    HasBox4 (pairedRel A B E F)
```

For every finite field and every $d\ge8$, the paired system on label sets of size $q^d$ has a box. This holds for arbitrary arrays $A,B$ and offsets $E,F$. `paired_hasBox_of_odd` proves the same statement for $d\ge6$ when $q$ is odd (hypothesis `Odd (Fintype.card k)`).

**Lean excerpt**

```lean
theorem table_rank_ge_of_eight_le (hd : 8 ≤ d) (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (T : X1 → X2 → X3 → X4 → k) (hbf : ¬ HasBox4 (tableRel T)) :
    (∀ p0 z0, d + 1 ≤ (centered12 T p0 z0).rank) ∧
    (∀ p0 z0, d + 1 ≤ (centered13 T p0 z0).rank) ∧
    (∀ p0 z0, d + 1 ≤ (centered14 T p0 z0).rank)
```

A box-free table has centered rank at least $d+1$ across each of the three splits, for every choice of base points. This is the rank obstruction for $d\ge8$ over every finite field. `table_rank_ge_of_odd` gives it for $d\ge6$ when $q$ is odd. Both follow from `rank_ge_all_splits_of_paired`. That lemma says, for any $d$ and any label sets, that if the paired system of dimension $d$ always has a box in each of the three pairings of these label sets, then every box-free table has the rank bound in all three splits. The label types may lie in arbitrary, different universes. A centered matrix of rank at most $d$ factors through `Fin d → k`, and this factorization is a paired system.

**Lean excerpt**

```lean
theorem threePart_hasBox_of_odd (hd : 3 ≤ d) (hodd : Odd (Fintype.card k))
    (hR : Fintype.card R = Fintype.card k ^ d) (hC : Fintype.card C = Fintype.card k ^ d)
    (A : R → C → Module.Dual k (Fin d → k)) (E : R → C → k) : HasBox3 (threeRel A E)
```

When $q$ is odd and $d\ge3$, construction (1) has a box for arbitrary $A$ and $E$. This is the first half of the three-part theorem: if (1) has no box, then $q$ is even. The rectangle test is proved per rectangle, as the landing page states it, and for genuine linear functionals:

**Lean excerpt**

```lean
theorem rect_test_at_dual (A : R → C → Module.Dual k (Fin d → k)) (E : R → C → k)
    {r s : R} {c c' : C} :
    HasBox3Over (threeRel A E) r s c c' ↔
      (∃ h : Fin d → k, h ≠ 0 ∧ (A r c' - A r c) h = 0 ∧ (A s c - A r c) h = 0 ∧
        (A s c' - A r c) h = 0) ∧
      ∃ w : Fin d → k, (A r c - A r c' - A s c + A s c') w = E r c - E r c' - E s c + E s c'
```

There is a box over the rows $r,s$ and columns $c,c'$ exactly when a nonzero vector is annihilated by the three differences $A_{ij}-A_{00}$ (that is, $\dim L\lt d$) and equation (2) $(\Delta A)(w)=\Delta E$ has a solution. `rect_test_at` is the same statement for `threeRelDot`, with `annP` for the annihilation condition. `rect_test_dual` and `rect_test` give the existential form: construction (1) has a box exactly when some rectangle with distinct rows and distinct columns passes the test.

## Proof route

The four-part proof follows [paired.md](paired.md). The real-number counting estimates are replaced by exact rational inequalities. Its steps are:

1. the common-column bound;
2. Cauchy–Schwarz and coset averaging;
3. a variance identity, which forces both arrays to be Latin squares when $d\ge6$;
4. the plane condition for every $j$ with $2j+2\le d$.

The deficit constants are $71/96$ for $q=2$ and $3/5$ for $q\ge3$. When $d\ge8$, the plane condition with $j=3$ makes every offset difference along a fixed pair of rows nonzero and pairwise distinct. That gives an injection of $q^d$ columns into $k$, a contradiction. In odd characteristic, the abstract lemma `reflection_card_le` handles the rest. It covers a Latin square over a finite abelian group of odd prime exponent with the reflection rule, and bounds the group order by the square of a row-difference bound. The three-part proof uses the same reflection lemma, with the rectangle test supplying the row-difference bound.

## Coverage

Formalized completely:

* the four-part box theorem and the rank obstruction for $d\ge8$ over every finite field;
* both of these for $d\ge6$ over finite fields of odd order;
* the conditional rank reduction for every $d$;
* the rectangle test, per rectangle and in existential form, for genuine linear functionals and for the dot-product form;
* the statement that a box-free construction (1) forces $q$ even.

### Separate binary argument

A separate [research module](https://github.com/1337isnot1337/solved-conjectures/blob/22faa63db307491cc828bb536f8f3b43ceda7021/research/erdos-1158-four-dimensional-box/BinaryBoxes.lean) covers the binary field for $`d\ge6`$. In particular, `paired_hasBox_binary` and `rank_binary` include dimensions six and seven for $`q=2`$ using a different counting argument. The [binary proof and checks](https://github.com/1337isnot1337/solved-conjectures/blob/22faa63db307491cc828bb536f8f3b43ceda7021/research/erdos-1158-four-dimensional-box/BINARY.md) use the shared module as a dependency. They do not extend to larger even fields.

### Outside the shared module

* The four-part theorem and the rank obstruction for **even $q$ with $`d\in\{6,7\}`$**. The written argument uses the even-characteristic part of Section 3 of [paired.md](paired.md) (Hurwitz–Radon for $q=2$, and the trace-pairing radical count for $q>2$) and the symplectic argument of [seven.md](seven.md). The README's claim for every $d\ge6$ over every field is therefore only partly formalized, and the theorem names state their hypotheses `8 ≤ d` or `Odd (Fintype.card k)`.
* The even-characteristic structure in the three-part theorem: the bijections $u,v,\tau$ with $A(r,c)=\tau(u(r)+v(c))$.
* The [classification](classification.md) and the [finite-difference line results](skew.md).

## Checks

Command: `lake env lean -DwarningAsError=true Conjectures/Erdos1158AffineBoxes.lean` (Lean 4 toolchain and Mathlib as pinned in `lean/`). Result: no errors or warnings. The module contains no `#print` commands, so it prints nothing while building. A separate file containing the module and `#print axioms` lines for `paired_hasBox_of_eight_le`, `paired_hasBox_of_odd`, `table_rank_ge_of_eight_le`, `table_rank_ge_of_odd`, `rank_ge_all_splits_of_paired`, `threePart_hasBox_of_odd`, `rect_test`, `rect_test_at`, `rect_test_dual` and `rect_test_at_dual` reports `[propext, Classical.choice, Quot.sound]` for each. `lean/ProofAudit.lean` audits the same declarations. The module imports narrow Mathlib files, not all of Mathlib. `lean/Conjectures.lean` imports it.

The "Lean status" line on [the landing page](README.md) and the row in [the partial verification register](../../docs/lean-status-partial.md) record this partial formalization.
