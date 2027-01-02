# Lean formalization of the common-reference results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean proof with Claude Opus 5.6 in [#4034](https://github.com/1337isnot1337/solved-conjectures/pull/4034).

The Lean module `Conjectures.RotaCommonReferenceDistance` (namespace `RotaCommonReferenceDistance`) proves the theorem of the exchange-distance proof, the sparse-dependency theorem with its vector family, and the online last-row theorem. They hold for every Mathlib `Matroid` of finite rank $`n`$, on any ground set. No published theorem is assumed: the Latin square completion and the local lemma that the proofs need are proved in the module. It contains no `sorry`, custom axiom or `native_decide`, and every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/RotaCommonReferenceDistance.lean), with the proofs in [Latin](../../lean/Conjectures/RotaCommonReferenceDistance/Latin.lean), [PermLLL](../../lean/Conjectures/RotaCommonReferenceDistance/PermLLL.lean), [Shifts](../../lean/Conjectures/RotaCommonReferenceDistance/Shifts.lean), [Exchange](../../lean/Conjectures/RotaCommonReferenceDistance/Exchange.lean), [Reference](../../lean/Conjectures/RotaCommonReferenceDistance/Reference.lean), [Sparse](../../lean/Conjectures/RotaCommonReferenceDistance/Sparse.lean), [Online](../../lean/Conjectures/RotaCommonReferenceDistance/Online.lean) and [Example](../../lean/Conjectures/RotaCommonReferenceDistance/Example.lean).

## Definitions

- `IsTransversalDecomposition M Bs T`: row $`i`$ is the base `Bs i`, and `T i a` is the element that it contributes to column $`a`$. Each `T i` is a bijection from the columns onto `Bs i`. The entries of every column are distinct and form a base of $`M`$. Equal elements in different rows count as different occurrences.
- `IsExchangeLabelling M B R r`: a bijection `r` from the reference base $`B`$ to the base $`R`$. Common elements label themselves, and $`B-x+r(x)`$ is a base for every other label $`x`$.
- `Special B r (i, x)`: the label $`x \in B`$ is replaced by another element in row $`i`$.
- `Arc M B r (i, x) (j, y)`: both cells are special, $`i \ne j`$, $`x \ne y`$, and $`y`$ lies in Mathlib's fundamental circuit of the element in cell $`(i,x)`$ with respect to $`B`$.
- `Forbidden M e r i d`: the residue $`d`$ is nonzero, and some special cell of row $`i`$ with label $`x`$ has the label $`x+d`$ in its fundamental circuit.

## Total exchange distance at most the rank

`exists_isTransversalDecomposition_of_distance_le` is the theorem of [PROOF.md](PROOF.md). If $`n`$ bases of a rank-$`n`$ matroid satisfy $`\sum_i |B_i \setminus B| \le n`$ for one base $`B`$, their rows decompose into $`n`$ transversal bases.

**Lean excerpt**

```lean
theorem exists_isTransversalDecomposition_of_distance_le (M : Matroid α) (n : ℕ)
    (hr : M.eRank = n) (B : Set α) (hB : M.IsBase B) (Bs : Fin n → Set α)
    (hBs : ∀ i, M.IsBase (Bs i)) (hdist : ∑ i, (Bs i \ B).ncard ≤ n) :
    ∃ T : Fin n → Fin n → α, IsTransversalDecomposition M Bs T
```

The Lean proof does not use the Andersen–Hilton classification. It applies a completion theorem to all special cells except one.

- `exists_latin_injOn`: for fewer than $`n`$ cells of an $`n \times n`$ array there is a Latin square with distinct entries in those cells. This is the case of Evans's completion theorem in which every prescribed symbol is used once. The proof is Smetaniuk's bordering argument.
- After this step at most one column has two special cells. If there is such a column, some other column has none.
- `column_of_pair` and `repair`: a column with two special cells is already a base unless each of the two elements depends on the label of the other. In that case the two columns can be exchanged along a cycle or a path of rows so that both become bases. This extends the two-column swap of the written proof.

`not_exists_latin_injOn` shows that the exceptional pattern of the written proof is a real obstruction. Fix a row and a column of the array of rows and labels. If each of $`n`$ cells lies in that row or in that column, but their common cell is not among them, no Latin square separates the cells.

## Sparse dependencies

`exists_isExchangeLabelling` proves by Hall's theorem that every base has an exchange labelling by a finite reference base. `label_mem_closure_of_acyclic` is the criterion that acyclic columns suffice.

`exists_isTransversalDecomposition_of_sparse` is the theorem of [SPARSE-DEPENDENCIES.md](SPARSE-DEPENDENCIES.md). It applies to any chosen exchange labellings. Every row has at most $`m`$ special cells and every cell has at most $`D`$ outgoing arcs. If $`D=0`$ or $`(256m+4)D \le n`$, the decomposition exists. The numbers $`m`$ and $`D`$ are arbitrary upper bounds, so the exact maxima are allowed.

**Lean excerpt**

```lean
theorem exists_isTransversalDecomposition_of_sparse (M : Matroid α) (n : ℕ) (hr : M.eRank = n)
    (B : Set α) (hB : M.IsBase B) (Bs : Fin n → Set α) (hBs : ∀ i, M.IsBase (Bs i))
    (r : Fin n → α → α) (hrl : ∀ i, IsExchangeLabelling M B (Bs i) (r i)) (m D : ℕ)
    (hm : ∀ i, {x | Special B r (i, x)}.ncard ≤ m)
    (hD : ∀ c, {c' | Arc M B r c c'}.ncard ≤ D) (h : D = 0 ∨ (256 * m + 4) * D ≤ n) :
    ∃ T : Fin n → Fin n → α, IsTransversalDecomposition M Bs T
```

`exists_shifts` chooses the row shifts. It rests on `ncard_inter_avoid_mul_le`, the negative dependence of canonical events for a random bijection (Lu and Székely), and on `exists_bijection_avoiding`, the resulting local lemma. The abstract asymmetric local lemma is `PropertyB.lll` from the shared package.

The vector family is formalized over any field, in the matroid of linear independence on the functions from `ZMod n` to the field.

- `sparse_family_spec`: for $`m \lt n`$ every row is a base, and every row and every reference label has exactly $`m`$ special cells. All outdegrees are at most $`m`$, and there are $`nm`$ special cells in total. For $`m \gt 0`$ the dependency digraph has a directed cycle.
- `sparse_family_fundCircuit`: the fundamental circuit of the special entry with label $`x`$ contains exactly the labels $`x`$ and $`x+1`$.
- `sparse_family_numbers`: for $`n \ge 289`$ and $`m=\lfloor\sqrt n/17\rfloor`$ the bound $`(256m+4)m \le n`$ holds, and $`n^{3/2}/34 \le nm \le n^{3/2}/17`$.
- `sparse_family_decomposes`: these rows therefore decompose into $`n`$ transversal bases.

## The online last row

`exists_online_placement` is the theorem of [ONLINE-LAST-ROW.md](ONLINE-LAST-ROW.md). Let $`n \ge 2`$, let the reference base be labelled by the residues modulo $`n`$, and let $`n-1`$ bases be given with exchange labellings. Let $`U`$ bound the number of forbidden residues per row and the number of rows that forbid a given residue. If $`128U \le n-1`$ and $`(1024m+4)D \le n-1`$, there is one placement $`T`$ of the $`n-1`$ rows with these properties.

- The entries of column $`a`$ are distinct and form a basis of the flat spanned by the reference elements other than $`e_a`$.
- For every rank-preserving extension $`N`$ of $`M`$ and every base $`L`$ of $`N`$, the last row $`L`$ can be placed so that all $`n`$ columns are bases of $`N`$.

An extension is a matroid $`N`$ on a possibly different type with a map $`f`$ that is injective on the ground set of $`M`$. The restriction of $`N`$ to the image is the image of $`M`$, and the ranks are equal. The placement is chosen before $`N`$, $`f`$ and $`L`$. In the theorem the type of $`N`$ lies in one arbitrary universe. `online_completion` derives the last property from the other two for an extension in any universe, so one placement serves them all. If there are no forbidden residues and no arcs, taking $`U=D=0`$ satisfies both numerical hypotheses, which is the unconditional case of the written statement.

**Lean excerpt**

```lean
theorem exists_online_placement (M : Matroid α) (n : ℕ) (hn : 2 ≤ n) (hr : M.eRank = n)
    (e : ZMod n → α) (he : Function.Injective e) (hB : M.IsBase (range e))
    (Bs : Fin (n - 1) → Set α) (hBs : ∀ i, M.IsBase (Bs i)) (r : Fin (n - 1) → α → α)
    (hrl : ∀ i, IsExchangeLabelling M (range e) (Bs i) (r i)) (m D U : ℕ)
    (hm : ∀ i, {x | Special (range e) r (i, x)}.ncard ≤ m)
    (hD : ∀ c, {c' | Arc M (range e) r c c'}.ncard ≤ D)
    (hUr : ∀ i, {d | Forbidden M e r i d}.ncard ≤ U)
    (hUc : ∀ d, {i | Forbidden M e r i d}.ncard ≤ U)
    (hU : 128 * U ≤ n - 1) (hmD : (1024 * m + 4) * D ≤ n - 1) :
    ∃ T : Fin (n - 1) → ZMod n → α,
      (∀ i, BijOn (T i) univ (Bs i)) ∧
      (∀ a, Function.Injective (fun i => T i a) ∧
        M.IsBasis (range fun i => T i a) (M.closure (range e \ {e a}))) ∧
      ∀ {β : Type*} (N : Matroid β) (f : α → β) (hf : InjOn f M.E), f '' M.E ⊆ N.E →
        N ↾ (f '' M.E) = M.map f hf → N.eRank = M.eRank → ∀ L, N.IsBase L →
          ∃ t : ZMod n → β, IsTransversalDecomposition N
            (fun o : Option (Fin (n - 1)) => o.elim L fun i => f '' Bs i)
            (fun o a => o.elim (t a) fun i => f (T i a))
```

## Not covered

- The unrestricted Rota basis conjecture remains open and is not addressed.
- The Andersen–Hilton classification of noncompletable partial Latin squares with $`n`$ entries is not formalized. In particular, Lean does not prove that the pattern in `not_exists_latin_injOn` is the only obstruction. The theorems above do not depend on this.
- Evans's completion theorem is proved only for prescribed symbols that are used once each.
- The comparisons with other papers in the README and the source notes are not formal statements.
