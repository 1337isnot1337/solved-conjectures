import Conjectures.BlowupThresholdInterval.Objects
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Step 4 of the upper bound: a maximal graph is a blowup of a graph of bounded size
-/

set_option linter.unusedSectionVars false

namespace BlowupThresholdInterval

open SimpleGraph Finset

/-- If adjacency in `G` depends only on a type `τ v` of the vertices, then `G` is a blowup of an
`H`-free graph with at most as many vertices as there are types. -/
lemma exists_small_template {V W X : Type*} [Fintype X] {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : H.Free G) (τ : V → X)
    (hτ : ∀ u v u' v', τ u = τ u' → τ v = τ v' → G.Adj u v → G.Adj u' v') :
    ∃ m ≤ Fintype.card X, ∃ F : SimpleGraph (Fin m), H.Free F ∧ IsBlowup G F := by
  classical
  let e := Fintype.equivFin (Set.range τ)
  let s : Fin (Fintype.card (Set.range τ)) → V := fun i => (e.symm i).2.choose
  have hs : ∀ i, τ (s i) = (e.symm i : X) := fun i => (e.symm i).2.choose_spec
  have hsi : Function.Injective s := fun i j hij => by
    have : (e.symm i : X) = e.symm j := by rw [← hs, ← hs, hij]
    exact e.symm.injective (Subtype.ext this)
  refine ⟨Fintype.card (Set.range τ), Fintype.card_le_of_injective _ Subtype.val_injective,
    G.comap s, fun hc => hG (hc.trans ⟨⟨⟨s, fun h => h⟩, hsi⟩⟩), fun v => e ⟨τ v, v, rfl⟩, ?_⟩
  intro u v
  have hv : ∀ v, τ (s (e ⟨τ v, v, rfl⟩)) = τ v := fun v => by rw [hs]; simp
  rw [SimpleGraph.comap_adj]
  exact ⟨hτ _ _ _ _ (hv u).symm (hv v).symm, hτ _ _ _ _ (hv u) (hv v)⟩

/-- The vertices of `κ+1+N` disjoint triangles of `H (κ+1) N`. -/
def tr {κ N : ℕ} : Fin (κ + 1) ⊕ Fin N → Fin 3 → HV (κ + 1) N
  | .inl j, r => if r = 0 then .u ⟨j, by omega⟩ else .f j (decide (r = 1))
  | .inr i, r => .tri i r

lemma tr_adj {κ N : ℕ} (i : Fin (κ + 1) ⊕ Fin N) {r r' : Fin 3} (h : r ≠ r') :
    (H (κ + 1) N).Adj (tr i r) (tr i r') := by
  rcases i with j | i
  · fin_cases r <;> fin_cases r' <;> simp_all [tr, H, HRel]
  · exact H_adj ⟨rfl, h⟩ (by simpa [tr] using h)

lemma tr_inj {κ N : ℕ} {i j : Fin (κ + 1) ⊕ Fin N} {r r' : Fin 3} (h : tr i r = tr j r') :
    i = j := by
  rcases i with i | i <;> rcases j with j | j <;> simp only [tr] at h
  · split_ifs at h
    · simp only [HV.u.injEq, Fin.mk.injEq] at h
      rw [Fin.ext h]
    · simp only [HV.f.injEq] at h
      rw [h.1]
  · split_ifs at h
  · split_ifs at h
  · simp only [HV.tri.injEq] at h; rw [h.1]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- There are `j` pairwise disjoint objects. -/
def Fam (G : SimpleGraph V) (c : V → Bool) (T : Finset V) (j : ℕ) : Prop :=
  ∃ o : Fin j → Bool → V, (∀ i, IsObj G c T (o i)) ∧
    ∀ i i', i ≠ i' → Disjoint (univ.image (o i)) (univ.image (o i'))

/-- The completion `G'` of the written proof: all edges between the parts and all edges at `T`
are added. -/
def compl (G : SimpleGraph V) (c : V → Bool) (T : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ c u ≠ c v ∨ u ∈ T ∨ v ∈ T)
  symm := ⟨fun u v h => ⟨h.1.symm, by
    rcases h.2 with h | h | h | h
    exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr (Or.inr h)),
      Or.inr (Or.inr (Or.inl h))]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A triangle of the completion contains an object. -/
lemma obj_of_triangle {G : SimpleGraph V} {c : V → Bool} {T : Finset V} (x : Fin 3 → V)
    (hx : ∀ r r', r ≠ r' → (compl G c T).Adj (x r) (x r')) :
    ∃ o : Bool → V, IsObj G c T o ∧ ∀ b, ∃ r, o b = x r := by
  by_cases hT : ∃ r, x r ∈ T
  · obtain ⟨r, hr⟩ := hT
    exact ⟨fun _ => x r, Or.inl ⟨rfl, hr⟩, fun _ => ⟨r, rfl⟩⟩
  · push Not at hT
    obtain ⟨r, r', hne, hc⟩ : ∃ r r', r ≠ r' ∧ c (x r) = c (x r') := by
      obtain ⟨r, r', hne, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun r => c (x r)) (by simp)
      exact ⟨r, r', hne, hc⟩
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

/-- **Step 4.** If a maximal `H (κ+1) N`-free graph has fewer than `K = κ+1+N` disjoint objects,
then it is a blowup of an `H (κ+1) N`-free graph with at most `2K + 2·2^(2K)` vertices. -/
theorem bounded_template {G : SimpleGraph V} {c : V → Bool} {T : Finset V} {κ N K : ℕ}
    (hK : K = κ + 1 + N) (hG : MaximalFree (H (κ + 1) N) G) (hfam : ¬ Fam G c T K) :
    ∃ m ≤ 2 * K + 2 * 2 ^ (2 * K), ∃ F : SimpleGraph (Fin m),
      (H (κ + 1) N).Free F ∧ IsBlowup G F := by
  classical
  -- the completion is `H`-free, hence equal to `G`
  have hfree : (H (κ + 1) N).Free (compl G c T) := by
    rintro ⟨φ⟩
    refine hfam ?_
    subst hK
    choose o ho1 ho2 using fun i : Fin (κ + 1) ⊕ Fin N =>
      obj_of_triangle (G := G) (c := c) (T := T) (fun r => φ (tr i r))
        fun r r' h => φ.toHom.map_adj (tr_adj i h)
    refine ⟨fun i => o (finSumFinEquiv.symm i), fun i => ho1 _, fun i i' hii => ?_⟩
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hv
    obtain ⟨b', -, hb'⟩ := Finset.mem_image.1 hv'
    obtain ⟨r, hr⟩ := ho2 _ b
    obtain ⟨r', hr'⟩ := ho2 _ b'
    have := φ.injective ((hr.symm.trans (hb.trans hb'.symm)).trans hr')
    exact hii (finSumFinEquiv.symm.injective (tr_inj this))
  have hle : compl G c T ≤ G := hG.2 hfree fun u v huv => ⟨huv.ne, Or.inl huv⟩
  have hcross : ∀ u v, c u ≠ c v → G.Adj u v := fun u v h =>
    hle ⟨fun e => h (e ▸ rfl), Or.inr (Or.inl h)⟩
  -- a maximal family of disjoint objects; `R` is the set of its ends
  obtain ⟨R, hR, hRo⟩ : ∃ R : Finset V, #R ≤ 2 * K ∧
      ∀ o : Bool → V, IsObj G c T o → ∃ b, o b ∈ R := by
    have hex : ∃ j, ¬ Fam G c T j := ⟨K, hfam⟩
    have h0 : Fam G c T 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
      exact Nat.find_spec hex (h ▸ h0)
    have hj1 : ¬ Fam G c T (j + 1) := hj ▸ Nat.find_spec hex
    have hj2 : Fam G c T j := not_not.1 (Nat.find_min hex (by omega))
    have hjK : j < K := by have := Nat.find_min' hex hfam; omega
    obtain ⟨o, ho, hod⟩ := hj2
    refine ⟨univ.biUnion fun i => univ.image (o i), ?_, ?_⟩
    · refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => Finset.card_image_le).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    · intro o' ho'
      by_contra hcon
      push Not at hcon
      have hd : ∀ i, Disjoint (univ.image o') (univ.image (o i)) := by
        intro i
        rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
        exact hcon b (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hv'⟩)
      refine hj1 ⟨Fin.cons o' o, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using ho'
        · simpa using ho i
      · intro i i'
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
        · intro h; exact (h rfl).elim
        · intro _; simpa using hd i'
        · intro _; simpa using (hd i).symm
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
  let τ : V → R ⊕ (Bool × Finset R) := fun v =>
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
  obtain ⟨m, hm, F, hF⟩ := exists_small_template hG.1 τ (by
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
  refine ⟨m, hm.trans ?_, F, hF⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_finset,
    Fintype.card_coe]
  exact Nat.add_le_add hR (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hR))

/-- The disjoint union of all `H`-free graphs with at most `M` vertices is one finite `H`-free
template, because `H` is connected. -/
theorem exists_common_template {W : Type*} {H : SimpleGraph W} (hH : H.Connected) (M : ℕ) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧
      ∀ {V : Type*} (G : SimpleGraph V) (m' : ℕ) (F' : SimpleGraph (Fin m')), m' ≤ M → H.Free F' →
        IsBlowup G F' → IsBlowup G F := by
  classical
  let J := Σ i : Fin (M + 1), {F : SimpleGraph (Fin i.val) // H.Free F}
  let D : SimpleGraph (Σ j : J, Fin j.1.val) :=
    { Adj := fun x y => ∃ (j : J) (a b : Fin j.1.val), x = ⟨j, a⟩ ∧ y = ⟨j, b⟩ ∧ j.2.1.Adj a b
      symm := ⟨fun x y ⟨j, a, b, h1, h2, h3⟩ => ⟨j, b, a, h2, h1, h3.symm⟩⟩
      loopless := ⟨fun x ⟨j, a, b, h1, h2, h3⟩ => by
        rw [h1] at h2
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
        exact h3.ne h2⟩ }
  have hD : ∀ (j : J) (a b : Fin j.1.val), D.Adj ⟨j, a⟩ ⟨j, b⟩ ↔ j.2.1.Adj a b := by
    intro j a b
    constructor
    · rintro ⟨j', a', b', h1, h2, h3⟩
      cases h1
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
      rwa [h2]
    · intro h; exact ⟨j, a, b, rfl, rfl, h⟩
  have hfree : H.Free D := by
    rintro ⟨φ⟩
    obtain ⟨w0⟩ := hH.nonempty
    have hcomp : ∀ w, (φ w).1 = (φ w0).1 := by
      intro w
      obtain ⟨p⟩ := hH.preconnected w w0
      induction p with
      | nil => rfl
      | cons h _ ih =>
        obtain ⟨j, a, b, h1, h2, -⟩ := φ.toHom.map_adj h
        rw [← ih]
        exact (congrArg Sigma.fst h1).trans (congrArg Sigma.fst h2).symm
    have hg : ∀ w, ∃ a : Fin (φ w0).1.1.val, φ w = ⟨(φ w0).1, a⟩ := by
      intro w
      rw [← hcomp w]
      exact ⟨(φ w).2, rfl⟩
    choose g hg using hg
    refine (φ w0).1.2.2 ⟨⟨⟨g, ?_⟩, ?_⟩⟩
    · intro a b hab
      have := φ.toHom.map_adj hab
      change D.Adj (φ a) (φ b) at this
      rw [hg a, hg b, hD] at this
      exact this
    · intro a b hab
      apply φ.injective
      change φ a = φ b
      rw [hg a, hg b]
      exact congrArg _ hab
  let e := Finite.equivFin (Σ j : J, Fin j.1.val)
  refine ⟨_, D.comap e.symm, (free_congr_right (SimpleGraph.Iso.comap e.symm D)).2 hfree, ?_⟩
  rintro V G m' F' hm' hF' ⟨φ, hφ⟩
  let j : J := ⟨⟨m', by omega⟩, F', hF'⟩
  refine ⟨fun v => e ⟨j, φ v⟩, fun u v => ?_⟩
  rw [SimpleGraph.comap_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hD, hφ]

end BlowupThresholdInterval
