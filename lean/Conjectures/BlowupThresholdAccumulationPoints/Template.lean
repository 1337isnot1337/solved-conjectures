import Conjectures.BlowupThresholdAccumulationPoints.Embed
import Conjectures.BlowupThresholdInterval.Template

/-!
# Step 3 of the upper bound: a maximal graph is a blowup of a graph of bounded size
-/

namespace BlowupThresholdAccumulationPoints

open SimpleGraph Finset

open BlowupThresholdInterval (IsBlowup MaximalFree exists_small_template)

variable {V : Type*} {m k : ℕ}

/-- There are `j` pairwise disjoint objects. -/
def Fam (G : SimpleGraph V) (c : V → Fin m) (T : Finset V) (j : ℕ) : Prop :=
  ∃ o : Fin j → Bool → V, (∀ i, IsObj G c T (o i)) ∧ ∀ i i', i ≠ i' → ∀ a b, o i a ≠ o i' b

/-- The completion `G'` of the written proof: all edges between different parts and all edges at
`T` are added. -/
def compl (G : SimpleGraph V) (c : V → Fin m) (T : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ c u ≠ c v ∨ u ∈ T ∨ v ∈ T)
  symm := ⟨fun u v h => ⟨h.1.symm, by
    rcases h.2 with h | h | h | h
    exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr (Or.inr h)),
      Or.inr (Or.inr (Or.inl h))]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A complete graph on `m+1` vertices in the completion contains an object. -/
lemma obj_of_clique {G : SimpleGraph V} {c : V → Fin m} {T : Finset V} (x : Fin (m + 1) → V)
    (hx : ∀ r r', r ≠ r' → (compl G c T).Adj (x r) (x r')) :
    ∃ o : Bool → V, IsObj G c T o ∧ ∀ b, ∃ r, o b = x r := by
  by_cases hT : ∃ r, x r ∈ T
  · obtain ⟨r, hr⟩ := hT
    exact ⟨fun _ => x r, Or.inl ⟨rfl, hr⟩, fun _ => ⟨r, rfl⟩⟩
  · push Not at hT
    obtain ⟨r, r', hne, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun r => c (x r)) (by simp)
    refine ⟨fun b => if b then x r' else x r, Or.inr ?_, fun b => ?_⟩
    · have h1 := (hx r r' hne).2
      simp only [Bool.false_eq_true, ite_false, ite_true]
      refine ⟨?_, hc, hT r, hT r'⟩
      rcases h1 with h | h | h | h
      · exact h
      · exact absurd hc h
      · exact absurd h (hT r)
      · exact absurd h (hT r')
    · cases b
      · exact ⟨r, rfl⟩
      · exact ⟨r', rfl⟩

/-- **Step 3.** If a maximal `H m k`-free graph has fewer than `K = K m k` disjoint objects, then
it is a blowup of an `H m k`-free graph with at most `2K + m·2^(2K)` vertices. -/
theorem bounded_template {G : SimpleGraph V} {c : V → Fin m} {T : Finset V}
    (hG : MaximalFree (H m k) G) (hfam : ¬ Fam G c T (K m k)) :
    ∃ l ≤ 2 * K m k + m * 2 ^ (2 * K m k), ∃ F : SimpleGraph (Fin l),
      (H m k).Free F ∧ IsBlowup G F := by
  classical
  -- the completion is `H`-free, hence equal to `G`
  have hfree : (H m k).Free (compl G c T) := by
    rintro ⟨φ⟩
    refine hfam ?_
    choose o ho1 ho2 using fun i : Fin k ⊕ Fin ((m - 1) * (k - 1)) =>
      obj_of_clique (G := G) (c := c) (T := T) (fun r => φ (tr i r))
        fun r r' h => φ.toHom.map_adj (tr_adj i h)
    let e : Fin (K m k) ≃ Fin k ⊕ Fin ((m - 1) * (k - 1)) :=
      (finCongr (Nat.add_comm _ _)).trans finSumFinEquiv.symm
    refine ⟨fun i => o (e i), fun i => ho1 _, fun i i' hii a b hab => ?_⟩
    obtain ⟨r, hr⟩ := ho2 (e i) a
    obtain ⟨r', hr'⟩ := ho2 (e i') b
    have := φ.injective ((hr.symm.trans hab).trans hr')
    exact hii (e.injective (tr_inj this))
  have hle : compl G c T ≤ G := hG.2 hfree fun u v huv => ⟨huv.ne, Or.inl huv⟩
  have hcross : ∀ u v, c u ≠ c v → G.Adj u v := fun u v h =>
    hle ⟨fun e => h (e ▸ rfl), Or.inr (Or.inl h)⟩
  -- a maximal family of disjoint objects; `R` is the set of its ends
  obtain ⟨R, hR, hRo⟩ : ∃ R : Finset V, #R ≤ 2 * K m k ∧
      ∀ o : Bool → V, IsObj G c T o → ∃ b, o b ∈ R := by
    have hex : ∃ j, ¬ Fam G c T j := ⟨K m k, hfam⟩
    have h0 : Fam G c T 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
      exact Nat.find_spec hex (h ▸ h0)
    have hj1 : ¬ Fam G c T (j + 1) := hj ▸ Nat.find_spec hex
    have hj2 : Fam G c T j := not_not.1 (Nat.find_min hex (by omega))
    have hjK : j < K m k := by have := Nat.find_min' hex hfam; omega
    obtain ⟨o, ho, hod⟩ := hj2
    refine ⟨univ.image fun p : Fin j × Bool => o p.1 p.2, ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    · intro o' ho'
      by_contra hcon
      push Not at hcon
      have hd : ∀ i a b, o' a ≠ o i b := fun i a b h =>
        hcon a (Finset.mem_image.2 ⟨(i, b), Finset.mem_univ _, h.symm⟩)
      refine hj1 ⟨Fin.cons o' o, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using ho'
        · simpa using ho i
      · intro i i'
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
        · intro h; exact (h rfl).elim
        · intro _ a b; simpa using hd i' a b
        · intro _ a b; simpa using (hd i b a).symm
        · intro h; simpa using hod i i' fun e => h (e ▸ rfl)
  have hinner : ∀ u v, u ∉ R → v ∉ R → c u = c v → ¬ G.Adj u v := by
    intro u v hu hv hc hadj
    have hT : ∀ v, v ∉ R → v ∉ T := fun v hv hvT => by
      obtain ⟨b, hb⟩ := hRo (fun _ => v) (Or.inl ⟨rfl, hvT⟩)
      exact hv hb
    obtain ⟨b, hb⟩ := hRo (fun b => if b then v else u)
      (Or.inr ⟨by simpa using hadj, by simpa using hc, by simpa using hT u hu,
        by simpa using hT v hv⟩)
    cases b
    · exact hu (by simpa using hb)
    · exact hv (by simpa using hb)
  -- the type of a vertex
  let τ : V → R ⊕ (Fin m × Finset R) := fun v =>
    if h : v ∈ R then .inl ⟨v, h⟩ else .inr (c v, univ.filter fun r : R => G.Adj v r)
  have t1 : ∀ v (h : v ∈ R), τ v = .inl ⟨v, h⟩ := fun v h => by simp [τ, h]
  have t2 : ∀ v, v ∉ R → τ v = .inr (c v, univ.filter fun r : R => G.Adj v r) :=
    fun v h => by simp [τ, h]
  have hτR : ∀ u u', τ u = τ u' → u ∈ R → u' = u := by
    intro u u' h hu
    by_cases hu' : u' ∈ R
    · rw [t1 u hu, t1 u' hu'] at h
      simpa using h.symm
    · rw [t1 u hu, t2 u' hu'] at h; simp at h
  have hτN : ∀ u u', τ u = τ u' → u ∉ R → u' ∉ R ∧ c u = c u' ∧
      ∀ r ∈ R, G.Adj u r ↔ G.Adj u' r := by
    intro u u' h hu
    by_cases hu' : u' ∈ R
    · rw [t1 u' hu', t2 u hu] at h; simp at h
    · rw [t2 u hu, t2 u' hu', Sum.inr.injEq, Prod.mk.injEq] at h
      refine ⟨hu', h.1, fun r hr => ?_⟩
      have := Finset.ext_iff.1 h.2 ⟨r, hr⟩
      simpa using this
  obtain ⟨l, hl, F, hF⟩ := exists_small_template hG.1 τ (by
    intro u v u' v' hu hv hadj
    by_cases huR : u ∈ R
    · rw [hτR u u' hu huR]
      by_cases hvR : v ∈ R
      · rwa [hτR v v' hv hvR]
      · exact (((hτN v v' hv hvR).2.2 u huR).1 hadj.symm).symm
    · obtain ⟨huR', huc, hur⟩ := hτN u u' hu huR
      by_cases hvR : v ∈ R
      · rw [hτR v v' hv hvR]
        exact (hur v hvR).1 hadj
      · obtain ⟨hvR', hvc, -⟩ := hτN v v' hv hvR
        refine hcross _ _ fun hc => hinner u v huR hvR ?_ hadj
        rw [huc, hvc, hc])
  refine ⟨l, hl.trans ?_, F, hF⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset,
    Fintype.card_coe]
  exact Nat.add_le_add hR (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hR))

end BlowupThresholdAccumulationPoints
