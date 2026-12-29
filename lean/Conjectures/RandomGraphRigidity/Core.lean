import Conjectures.RandomGraphRigidity.Dense

/-!
# The core of a set of pairs (Step 2 of the sparse case, deterministic part)

`vcore E s` is the largest set `T` of vertices such that every vertex of `T` lies in more than `s`
pairs of `E` with the other end in `T`; the loop counts, since loops have the row 0 and lie in every
closure.  At most `s |V \ T|` pairs of `E` are not contained in `T` (`card_outside_le`, (5.1)).
-/

open Finset

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen row rk rs R clq)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

open scoped Classical in
/-- The other ends in `T` of the pairs of `E` with the end `v`. This includes `v` itself if the
loop at `v` is in `E`. -/
noncomputable def nbr (E : Set (Sym2 V)) (T : Finset V) (v : V) : Finset V :=
  T.filter fun u => s(v, u) ∈ E

theorem mem_nbr {E : Set (Sym2 V)} {T : Finset V} {v u : V} :
    u ∈ nbr E T v ↔ u ∈ T ∧ s(v, u) ∈ E := by simp [nbr]

theorem nbr_mono {E E' : Set (Sym2 V)} {T T' : Finset V} (hE : E ⊆ E') (hT : T ⊆ T') (v : V) :
    nbr E T v ⊆ nbr E' T' v := fun _ hu =>
  mem_nbr.2 ⟨hT (mem_nbr.1 hu).1, hE (mem_nbr.1 hu).2⟩

open scoped Classical in
/-- The largest set in which all vertices have more than `s` neighbours, where a vertex with a
loop in `E` counts as its own neighbour. -/
noncomputable def vcore (E : Set (Sym2 V)) (s : ℕ) : Finset V :=
  (univ.filter fun T : Finset V => ∀ v ∈ T, s < #(nbr E T v)).biUnion id

theorem subset_core {E : Set (Sym2 V)} {s : ℕ} {T : Finset V} (h : ∀ v ∈ T, s < #(nbr E T v)) :
    T ⊆ vcore E s := fun _ hv =>
  mem_biUnion.2 ⟨T, mem_filter.2 ⟨mem_univ _, h⟩, hv⟩

theorem lt_nbr_core {E : Set (Sym2 V)} {s : ℕ} {v : V} (hv : v ∈ vcore E s) :
    s < #(nbr E (vcore E s) v) := by
  obtain ⟨T, hT, hvT⟩ := mem_biUnion.1 hv
  have h := (mem_filter.1 hT).2
  exact (h v hvT).trans_le (card_le_card (nbr_mono subset_rfl (subset_core h) v))

theorem core_mono {E E' : Set (Sym2 V)} (h : E ⊆ E') (s : ℕ) : vcore E s ⊆ vcore E' s :=
  subset_core fun v hv => (lt_nbr_core hv).trans_le (card_le_card (nbr_mono h subset_rfl v))

open scoped Classical in
/-- The pairs of `E` that are not contained in `T`. -/
noncomputable def outside (E : Set (Sym2 V)) (T : Finset V) : Finset (Sym2 V) :=
  univ.filter fun e => e ∈ E ∧ e ∉ clq T

theorem mem_outside {E : Set (Sym2 V)} {T : Finset V} {e : Sym2 V} :
    e ∈ outside E T ↔ e ∈ E ∧ e ∉ clq T := by simp [outside]

/-- **Equation (5.1)**. -/
theorem card_outside_le (E : Set (Sym2 V)) (s : ℕ) :
    #(outside E (vcore E s)) ≤ s * #(vcore E s)ᶜ := by
  classical
  have key : ∀ (j : ℕ) (U : Finset V), vcore E s ⊆ U → #U = #(vcore E s) + j →
      #((outside E (vcore E s)).filter fun e => e ∈ clq U) ≤ s * j := by
    intro j
    induction j with
    | zero =>
      intro U hU hj
      have : vcore E s = U := eq_of_subset_of_card_le hU (by omega)
      rw [← this, Nat.mul_zero, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      exact fun e he => (mem_outside.1 he).2
    | succ j ih =>
      intro U hU hj
      obtain ⟨v, hv, hvs⟩ : ∃ v ∈ U, #(nbr E U v) ≤ s := by
        by_contra hc
        push Not at hc
        have := card_le_card (subset_core hc)
        omega
      have hvc : v ∉ vcore E s := fun h => absurd
        ((lt_nbr_core h).trans_le (card_le_card (nbr_mono subset_rfl hU v))) (not_lt.2 hvs)
      have h1 := ih (U.erase v) (fun u hu => mem_erase.2 ⟨fun h => hvc (h ▸ hu), hU hu⟩)
        (by rw [card_erase_of_mem hv]; omega)
      have h2 : ((outside E (vcore E s)).filter fun e => e ∈ clq U) ⊆
          ((outside E (vcore E s)).filter fun e => e ∈ clq (U.erase v)) ∪
            (nbr E U v).image fun u => s(v, u) := by
        intro e he
        obtain ⟨he1, he2⟩ := mem_filter.1 he
        by_cases hve : v ∈ e
        · obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hve
          exact mem_union_right _ (mem_image.2 ⟨u, mem_nbr.2
            ⟨(CodegreeRigidity.mem_clq.1 he2).2, (mem_outside.1 he1).1⟩, rfl⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨he1, fun x hx =>
            mem_erase.2 ⟨fun h => hve (h ▸ hx), he2 x hx⟩⟩)
      calc _ ≤ s * j + s := (card_le_card h2).trans ((card_union_le _ _).trans
            (Nat.add_le_add h1 (card_image_le.trans hvs)))
        _ = _ := by ring
  have h := key #(vcore E s)ᶜ univ (subset_univ _) (by
    rw [card_compl, card_univ, Nat.add_sub_cancel' (card_le_univ _)])
  rwa [filter_true_of_mem fun e _ => by rw [CodegreeRigidity.clq_univ]; trivial] at h

/-- Many pairs are not contained in `T`. -/
theorem le_card_outside (T : Finset V) :
    #Tᶜ * Fintype.card V ≤ 2 * #(outside Set.univ T) := by
  classical
  have h1 := sum_incident (outside Set.univ T)
  have h2 : ∑ e ∈ outside Set.univ T, #e.toFinset ≤ 2 * #(outside Set.univ T) := by
    refine (Finset.sum_le_sum fun e _ => card_toFinset_le e).trans_eq ?_
    rw [sum_const, smul_eq_mul, mul_comm]
  refine le_trans ?_ (h1.trans_le h2)
  calc #Tᶜ * Fintype.card V = ∑ v ∈ Tᶜ, #(inc v) := by
        rw [Finset.sum_congr rfl fun v _ => card_inc v, sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ Tᶜ, #((outside Set.univ T).filter fun e => v ∈ e) := by
        refine Finset.sum_le_sum fun v hv => card_le_card fun e he => ?_
        obtain ⟨u, -, rfl⟩ := mem_image.1 he
        exact mem_filter.2 ⟨mem_outside.2 ⟨trivial, fun h =>
          mem_compl.1 hv (CodegreeRigidity.mem_clq.1 h).1⟩, by simp⟩
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- The pairs of a larger set outside the core of `H`, counted with the core of the larger set. -/
theorem card_outside_core_le {H H' : Set (Sym2 V)} (h : H ⊆ H') (s : ℕ) :
    (#(outside H' (vcore H s)) : ℝ) ≤ s * #(vcore H' s)ᶜ +
      (#(vcore H s)ᶜ - #(vcore H' s)ᶜ) * Fintype.card V := by
  classical
  have h1 : outside H' (vcore H s) ⊆ outside H' (vcore H' s) ∪
      (vcore H' s \ vcore H s).biUnion inc := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_outside.1 he
    by_cases h2 : e ∈ clq (vcore H' s)
    · obtain ⟨x, hx, hxT⟩ : ∃ x ∈ e, x ∉ vcore H s := by
        by_contra hc; push Not at hc; exact he2 hc
      refine mem_union_right _ (mem_biUnion.2 ⟨x, mem_sdiff.2 ⟨h2 x hx, hxT⟩, ?_⟩)
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hx
      exact mem_image.2 ⟨u, mem_univ _, rfl⟩
    · exact mem_union_left _ (mem_outside.2 ⟨he1, h2⟩)
  have h2 : #(outside H' (vcore H s)) ≤ s * #(vcore H' s)ᶜ +
      #(vcore H' s \ vcore H s) * Fintype.card V := by
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add
      (card_outside_le H' s) (card_biUnion_le.trans_eq ?_)))
    rw [Finset.sum_congr rfl fun v _ => card_inc v, sum_const, smul_eq_mul]
  have hsub := core_mono h s
  have h3 : #(vcore H' s \ vcore H s) + #(vcore H' s)ᶜ = #(vcore H s)ᶜ := by
    rw [card_sdiff_of_subset hsub, card_compl, card_compl]
    have := card_le_card hsub
    have := card_le_univ (vcore H' s)
    omega
  have h4 : (#(vcore H' s \ vcore H s) : ℝ) + #(vcore H' s)ᶜ = #(vcore H s)ᶜ := by exact_mod_cast h3
  rw [← h4, add_sub_cancel_right]
  exact_mod_cast h2

/-- **The core grows**: if a set `H' ⊇ H` has many pairs outside the core of `H`, then the core of
`H'` is considerably larger. -/
theorem core_grows {H H' : Set (Sym2 V)} (h : H ⊆ H') {s : ℕ} {ρ : ℝ}
    (hn : 0 < Fintype.card V) (hs : (s : ℝ) ≤ ρ / 2 * Fintype.card V)
    (hρ : ρ * #(vcore H s)ᶜ * Fintype.card V ≤ #(outside H' (vcore H s))) :
    (#(vcore H' s)ᶜ : ℝ) ≤ (1 - ρ / 2) * #(vcore H s)ᶜ := by
  classical
  have h5 := card_outside_core_le h s
  have h4 : (#(vcore H' s)ᶜ : ℝ) ≤ #(vcore H s)ᶜ :=
    Nat.cast_le.2 (card_le_card (compl_subset_compl.2 (core_mono h s)))
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have h6 : (s : ℝ) * #(vcore H' s)ᶜ ≤ ρ / 2 * Fintype.card V * #(vcore H s)ᶜ := by
    have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    calc _ ≤ (s : ℝ) * #(vcore H s)ᶜ := by gcongr
      _ ≤ _ := by gcongr
  refine le_of_mul_le_mul_right ?_ hn'
  nlinarith

/-- The rank of the closure on its core, and of the whole closure. -/
theorem rk_core {p : Cfg d V} (hp : IsGen p) (E : Set (Sym2 V)) {s : ℕ} (hs : 1 ≤ s) :
    ((R d #(vcore {e | row p e ∈ rs p E} s) : ℕ) : ℝ) ≤
      rk p ({e | row p e ∈ rs p E} ∩ clq (vcore {e | row p e ∈ rs p E} s)) +
        (d : ℝ) ^ 2 * Fintype.card V / s := by
  classical
  set H : Set (Sym2 V) := {e | row p e ∈ rs p E}
  have h1 := rank_min_degree hp H (vcore H s) hs fun v hv => by
    refine ⟨(nbr H (vcore H s) v).erase v, fun u hu => (mem_nbr.1 (mem_of_mem_erase hu)).1,
      by simp, ?_, fun u hu => (mem_nbr.1 (mem_of_mem_erase hu)).2⟩
    have h1 := lt_nbr_core hv
    have h2 := pred_card_le_card_erase (s := nbr H (vcore H s) v) (a := v)
    omega
  have h2 : R d #(vcore H s) ≤ d * #(vcore H s) := by
    unfold R
    refine (Finset.sum_le_sum fun i _ => min_le_right i d).trans_eq ?_
    rw [sum_const, card_range, smul_eq_mul, mul_comm]
  have h2' : ((R d #(vcore H s) : ℕ) : ℝ) ≤ d * #(vcore H s) := by exact_mod_cast h2
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h3 : (d : ℝ) * #(vcore H s) * (d / s) ≤ (d : ℝ) ^ 2 * Fintype.card V / s := by
    have : (#(vcore H s) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    calc _ = (d : ℝ) ^ 2 * #(vcore H s) / s := by ring
      _ ≤ _ := by gcongr
  linarith

theorem R_add_le (d t a : ℕ) : R d (t + a) ≤ R d t + d * a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc, CodegreeRigidity.R_succ]
    have := min_le_right (t + a) d
    calc _ ≤ R d t + d * a + d := Nat.add_le_add ih this
      _ = _ := by ring

theorem rk_closure (p : Cfg d V) (E : Set (Sym2 V)) : rk p {e | row p e ∈ rs p E} = rk p E :=
  le_antisymm (Submodule.finrank_mono (CodegreeRigidity.rs_le.2 fun _ he => he))
    (CodegreeRigidity.rk_mono p fun _ he => CodegreeRigidity.row_mem he)

end RandomGraphRigidity
