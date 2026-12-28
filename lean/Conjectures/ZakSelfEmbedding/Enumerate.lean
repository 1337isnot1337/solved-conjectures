import Conjectures.ZakSelfEmbedding.Search

/-!
# Soundness of the enumeration by degrees

`cert_sound`: if the enumeration for the degrees of `F` succeeds and `F` does not embed in its
complement, then `F` is contained in one of the listed codes.
-/

open Finset

namespace ZakSelfEmbedding

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- `F` is contained in the coded graph on `0, …, n - 1`. -/
def InCode (F : SimpleGraph V) (n T : ℕ) : Prop := ∃ φ : V → ℕ, Function.Injective φ ∧
  (∀ x, φ x < n) ∧ ∀ x y, F.Adj x y → Adj' T (φ x) (φ y)

/-- A labelling by `0, …, n - 1` as a bijection. -/
lemma exists_labelling {n : ℕ} (hn : Fintype.card V = n) {φ : V → ℕ} (h1 : Function.Injective φ)
    (h2 : ∀ x, φ x < n) : ∃ e : V ≃ Fin n, ∀ x, (e x).val = φ x := by
  refine ⟨Equiv.ofBijective (fun x => ⟨φ x, h2 x⟩) ?_, fun x => rfl⟩
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin]
  exact ⟨fun x y h => h1 (by simpa using h), hn⟩

lemma selfPacks_of_inCode {F : SimpleGraph V} {n T : ℕ} (hn : Fintype.card V = n)
    (h : InCode F n T) (hT : CodePacks n T) : SelfPacks F := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  obtain ⟨ψ, g1, g2, g3⟩ := hT
  obtain ⟨e, he⟩ := exists_labelling hn h1 h2
  have hψ : Function.Injective (fun a : Fin n => (⟨ψ a, g1 a a.2⟩ : Fin n)) := fun a b h =>
    Fin.ext (g2 a a.2 b b.2 (by simpa using h))
  set p : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hψ) with hp
  have hf : ∀ x, φ ((e.trans (p.trans e.symm)) x) = ψ (φ x) := fun x => by
    rw [← he, ← he x]; simp [hp]
  have key : ∀ x y, φ x < φ y → F.Adj x y →
      ¬ F.Adj ((e.trans (p.trans e.symm)) x) ((e.trans (p.trans e.symm)) y) := by
    intro x y hlt hxy hadj
    have := h3 _ _ hadj
    rw [hf, hf] at this
    exact g3 _ _ hlt (h2 y) (h3 x y hxy) this
  refine ⟨e.trans (p.trans e.symm), fun x y hxy hadj => ?_⟩
  rcases lt_trichotomy (φ x) (φ y) with h | h | h
  · exact key x y h hxy hadj
  · exact hxy.ne (h1 h)
  · exact key y x h hxy.symm hadj.symm

/-! ## Insertion of a row -/

lemma testBit_tag (x t : ℕ) : (tag x).testBit (32 + t) = x.testBit t := by
  have : tag x = 2 ^ 32 * x + x % 4294967291 := by
    change x * 4294967296 + x % 4294967291 = _; ring
  rw [this, Nat.testBit_two_pow_mul_add _ ((Nat.mod_lt _ (by norm_num)).trans (by norm_num)),
    ite_eq_right (by omega), Nat.add_sub_cancel_left]

lemma testBit_ins (i w T t : ℕ) : (ins i w T).testBit (32 + t) =
    (T.testBit (32 + t) || ((w <<< (16 * i)).testBit t || (spread w <<< i).testBit t)) := by
  change (tag (T >>> 32 ||| (w <<< (16 * i) ||| spread w <<< i))).testBit _ = _
  rw [testBit_tag, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight]

lemma adj'_ins_of_adj' {i w T a b : ℕ} (h : Adj' T a b) : Adj' (ins i w T) a b := by
  rw [adj'_iff] at h ⊢
  exact ⟨h.1, by rw [testBit_ins, h.2, Bool.true_or]⟩

lemma adj'_ins {i w b : ℕ} (T : ℕ) (hi : i < 16) (hw : w < 2 ^ 15) (hb : w.testBit b = true) :
    Adj' (ins i w T) i b ∧ Adj' (ins i w T) b i := by
  have hb16 : b < 16 := by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hb
    exact absurd hb (by simp)
  constructor
  · rw [adj'_iff, testBit_ins, Nat.testBit_shiftLeft]
    simp [hb16, hb]
  · rw [adj'_iff, testBit_ins, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    have := testBit_spread hw b (r := 0) (by norm_num)
    rw [add_zero] at this
    simp [hi, hb, this]

/-! ## The classes of unprocessed vertices -/

/-- The data of a class are correct for the vertex `x`, when the vertices in `P` are processed. -/
def Cor (F : SimpleGraph V) (P : Finset V) (φ : V → ℕ) (w c d : ℕ) (x : V) : Prop :=
  (∀ y ∈ P, F.Adj x y → w.testBit (φ y) = true) ∧ (F.neighborFinset x \ P).card = c ∧
    F.degree x = d

/-- The classes describe the vertices in `U`. -/
def Desc (F : SimpleGraph V) (P : Finset V) (φ : V → ℕ) : Cls → Finset V → Prop
  | Cls.nil, U => U = ∅
  | Cls.cons w c s d tl, U => 0 < s ∧ w < 2 ^ 15 ∧ ∃ X ⊆ U, X.card = s ∧
      (∀ x ∈ X, Cor F P φ w c d x) ∧ Desc F P φ tl (U \ X)

variable {F : SimpleGraph V} {P : Finset V} {φ : V → ℕ}

lemma Desc.congr {φ' : V → ℕ} (h : ∀ y ∈ P, φ y = φ' y) {cl : Cls} {U : Finset V}
    (hD : Desc F P φ cl U) : Desc F P φ' cl U := by
  induction cl generalizing U with
  | nil => exact hD
  | cons w c s d tl ih =>
    obtain ⟨h1, h2, X, h3, h4, h5, h6⟩ := hD
    exact ⟨h1, h2, X, h3, h4, fun x hx => ⟨fun y hy hxy => h y hy ▸ (h5 x hx).1 y hy hxy,
      (h5 x hx).2⟩, ih h6⟩

lemma desc_mk0 {w c s d : ℕ} {tl : Cls} {U X : Finset V} (hw : w < 2 ^ 15) (hX : X ⊆ U)
    (hs : X.card = s) (hc : ∀ x ∈ X, Cor F P φ w c d x) (ht : Desc F P φ tl (U \ X)) :
    Desc F P φ (mk0 w c s d tl) U := by
  rw [mk0, z_eq]
  split_ifs with h
  · rw [h, card_eq_zero] at hs
    rwa [hs, sdiff_empty] at ht
  · exact ⟨Nat.pos_of_ne_zero h, hw, X, hX, hs, hc, ht⟩

lemma Cor.of_not_adj {x₀ x : V} {w c d : ℕ} (h : Cor F P φ w c d x) (hx : ¬ F.Adj x₀ x) :
    Cor F (insert x₀ P) φ w c d x := by
  refine ⟨fun y hy hxy => ?_, ?_, h.2.2⟩
  · rcases mem_insert.mp hy with rfl | hy
    · exact absurd hxy.symm hx
    · exact h.1 y hy hxy
  · rw [← h.2.1]
    congr 1
    ext y
    simp only [mem_sdiff, mem_neighborFinset, mem_insert, not_or]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => hx (e ▸ h.1.symm), h.2⟩⟩

lemma Cor.of_adj {x₀ x : V} {w c d : ℕ} (h : Cor F P φ w c d x) (hx : F.Adj x₀ x)
    (h0 : x₀ ∉ P) : Cor F (insert x₀ P) φ (w ||| 2 ^ φ x₀) (c - 1) d x := by
  refine ⟨fun y hy hxy => ?_, ?_, h.2.2⟩
  · rw [Nat.testBit_or]
    rcases mem_insert.mp hy with rfl | hy
    · simp
    · rw [h.1 y hy hxy, Bool.true_or]
  · rw [← h.2.1, ← card_erase_of_mem (a := x₀) (by simp [hx.symm, h0])]
    congr 1
    ext y
    simp only [mem_sdiff, mem_neighborFinset, mem_insert, not_or, mem_erase]
    tauto

lemma splitCls_sound {w c d w' : ℕ} {ih : ℕ → (Cls → Bool) → Bool} {K : Cls → Bool} (s : ℕ)
    {t need : ℕ} (h : splitCls w c d w' ih K s t need = true) (u : ℕ) (h1 : u ≤ s)
    (h2 : u ≤ need) :
    ih (need - u) (fun L => K (mk0 w' (c - 1) (t + u) d (mk0 w c (s - u) d L))) = true := by
  induction s generalizing t need u with
  | zero =>
    obtain rfl : u = 0 := by omega
    exact h
  | succ s hs =>
    change ifb _ (z _ _ (splitCls w c d w' ih K s (t + 1) (need - 1))) _ = true at h
    rw [ifb_eq, z_eq] at h
    split_ifs at h with h3 h4
    · obtain rfl : u = 0 := by omega
      exact h3
    · cases u with
      | zero => exact h3
      | succ u =>
        have := hs h u (by omega) (by omega)
        rw [show need - 1 - u = need - (u + 1) by omega, show t + 1 + u = t + (u + 1) by omega,
          show s - u = s + 1 - (u + 1) by omega] at this
        exact this

/-- One continuation of `dist` describes the classes after `x₀` has been processed. -/
lemma dist_sound {x₀ : V} (h0 : x₀ ∉ P) (hφ : φ x₀ < 15) {md : ℕ → ℕ}
    (hmd : ∀ y, y ≠ x₀ → (md (F.degree y) = 1 → ¬ F.Adj x₀ y) ∧
      (2 ≤ md (F.degree y) → F.Adj x₀ y)) (cl : Cls) {U : Finset V} {need : ℕ} (hU : x₀ ∉ U)
    (hD : Desc F P φ cl U) (hneed : (U.filter (F.Adj x₀)).card = need) :
    ∃ cl', Desc F (insert x₀ P) φ cl' U ∧
      ∀ K, dist (2 ^ φ x₀) md cl need K = true → K cl' = true := by
  induction cl generalizing U need with
  | nil =>
    change U = ∅ at hD
    subst hD
    rw [filter_empty, card_empty] at hneed
    subst hneed
    exact ⟨Cls.nil, rfl, fun K hK => hK⟩
  | cons w c s d tl ih =>
    obtain ⟨h1, h2, X, h3, h4, h5, h6⟩ := hD
    have hUX : x₀ ∉ U \ X := fun h => hU (mem_sdiff.mp h).1
    have hXne : ∀ x ∈ X, x ≠ x₀ := fun x hx e => hU (e ▸ h3 hx)
    have hw' : w ||| 2 ^ φ x₀ < 2 ^ 15 :=
      Nat.or_lt_two_pow h2 (Nat.pow_lt_pow_right (by norm_num) hφ)
    have hsum : (X.filter (F.Adj x₀)).card + ((U \ X).filter (F.Adj x₀)).card = need := by
      rw [← hneed, ← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset h3]
      exact disjoint_filter_filter (disjoint_sdiff)
    have hdist : ∀ K, dist (2 ^ φ x₀) md (Cls.cons w c s d tl) need K =
        if c = 0 then dist (2 ^ φ x₀) md tl need (fun L => K (Cls.cons w c s d L)) else
        Nat.rec (splitCls w c d (w ||| 2 ^ φ x₀) (dist (2 ^ φ x₀) md tl) K s 0 need)
          (fun m _ => if m = 0 then dist (2 ^ φ x₀) md tl need (fun L => K (Cls.cons w c s d L))
            else if Nat.ble s need = true then dist (2 ^ φ x₀) md tl (need - s)
              (fun L => K (Cls.cons (w ||| 2 ^ φ x₀) (c - 1) s d L)) else true) (md d) := by
      intro K
      change z _ _ _ = _
      rw [z_eq]
      congr 1
      cases md d with
      | zero => change force _ _ = _; rw [force_eq]; rfl
      | succ m =>
        change z _ _ (ifb _ (force _ _) _) = _
        rw [z_eq, ifb_eq, force_eq]; rfl
    -- no vertex of the class is adjacent to `x₀`
    have hnone : (∀ x ∈ X, ¬ F.Adj x₀ x) → ∃ cl', Desc F (insert x₀ P) φ cl' U ∧
        ∀ K : Cls → Bool, dist (2 ^ φ x₀) md tl need (fun L => K (Cls.cons w c s d L)) = true →
          K cl' = true := by
      intro hX
      rw [filter_eq_empty_iff.mpr (fun x hx => hX x hx), card_empty, zero_add] at hsum
      obtain ⟨cl', g1, g2⟩ := ih hUX h6 hsum
      exact ⟨Cls.cons w c s d cl', ⟨h1, h2, X, h3, h4, fun x hx => (h5 x hx).of_not_adj (hX x hx),
        g1⟩, fun K hK => g2 _ hK⟩
    by_cases hc : c = 0
    · obtain ⟨cl', g1, g2⟩ := hnone fun x hx hadj => by
        have := (h5 x hx).2.1
        rw [hc, card_eq_zero] at this
        have hm : x₀ ∈ F.neighborFinset x \ P := by simp [hadj.symm, h0]
        rw [this] at hm
        exact absurd hm (notMem_empty _)
      exact ⟨cl', g1, fun K hK => g2 K (by rwa [hdist, ite_eq_left hc] at hK)⟩
    simp only [hdist, ite_eq_right hc]
    rcases hmdd : md d with _ | _ | m
    · -- a free class
      set X₁ := X.filter (F.Adj x₀) with hX₁
      have hX₁X : X₁ ⊆ X := filter_subset _ _
      obtain ⟨cl', g1, g2⟩ := ih (need := need - X₁.card) hUX h6 (by omega)
      refine ⟨mk0 (w ||| 2 ^ φ x₀) (c - 1) (0 + X₁.card) d (mk0 w c (s - X₁.card) d cl'), ?_,
        fun K hK => g2 _ (splitCls_sound s hK X₁.card (h4 ▸ card_le_card hX₁X) (by omega))⟩
      refine desc_mk0 hw' (hX₁X.trans h3) (by omega)
        (fun x hx => (h5 x (hX₁X hx)).of_adj (mem_filter.mp hx).2 h0) ?_
      refine desc_mk0 (X := X \ X₁) h2 (sdiff_subset_sdiff h3 le_rfl)
        (by rw [card_sdiff_of_subset hX₁X, h4]) (fun x hx => ?_) ?_
      · rw [mem_sdiff, hX₁, mem_filter, not_and] at hx
        exact (h5 x hx.1).of_not_adj (hx.2 hx.1)
      · rwa [sdiff_sdiff_left, sup_eq_union, union_sdiff_of_subset hX₁X]
    · -- no neighbours allowed
      exact hnone fun x hx => (hmd x (hXne x hx)).1 (by rw [(h5 x hx).2.2, hmdd])
    · -- all vertices are neighbours
      have hall : ∀ x ∈ X, F.Adj x₀ x := fun x hx =>
        (hmd x (hXne x hx)).2 (by rw [(h5 x hx).2.2, hmdd]; omega)
      rw [filter_true_of_mem hall, h4] at hsum
      obtain ⟨cl', g1, g2⟩ := ih (need := need - s) hUX h6 (by omega)
      refine ⟨Cls.cons (w ||| 2 ^ φ x₀) (c - 1) s d cl', ⟨h1, hw', X, h3, h4,
        fun x hx => (h5 x hx).of_adj (hall x hx) h0, g1⟩, fun K hK =>
        g2 (fun L => K (Cls.cons (w ||| 2 ^ φ x₀) (c - 1) s d L)) ?_⟩
      have hs : Nat.ble s need = true := Nat.ble_eq.mpr (by omega)
      simpa [hs] using hK

lemma small_sound {cl : Cls} {U : Finset V} {e : Bool} (hD : Desc F P φ cl U)
    (h : small cl e = true) : (∀ x ∈ U, F.degree x ≤ 2) ∧
      (e = true ∨ ∃ x ∈ U, ∀ y ∈ P, ¬ F.Adj x y) := by
  induction cl generalizing U e with
  | nil =>
    change U = ∅ at hD
    subst hD
    exact ⟨by simp, Or.inl h⟩
  | cons w c s d tl ih =>
    obtain ⟨h1, h2, X, h3, h4, h5, h6⟩ := hD
    change ifb _ (small tl _) _ = true at h
    rw [ifb_eq, ifb_eq] at h
    split_ifs at h with hd hw
    · obtain ⟨g1, -⟩ := ih h6 h
      refine ⟨fun x hx => ?_, Or.inr ?_⟩
      · by_cases hxX : x ∈ X
        · rw [(h5 x hxX).2.2]; exact Nat.ble_eq.mp hd
        · exact g1 x (mem_sdiff.mpr ⟨hx, hxX⟩)
      · obtain ⟨x, hx⟩ := card_pos.mp (h4 ▸ h1)
        refine ⟨x, h3 hx, fun y hy hxy => ?_⟩
        have := (h5 x hx).1 y hy hxy
        rw [Nat.eq_of_beq_eq_true hw] at this
        simp at this
    · obtain ⟨g1, g2⟩ := ih h6 h
      refine ⟨fun x hx => ?_, g2.imp id fun ⟨x, hx, h⟩ => ⟨x, (mem_sdiff.mp hx).1, h⟩⟩
      by_cases hxX : x ∈ X
      · rw [(h5 x hxX).2.2]; exact Nat.ble_eq.mp hd
      · exact g1 x (mem_sdiff.mpr ⟨hx, hxX⟩)

/-! ## The enumeration -/

/-- The restrictions of a rule hold for the graph. -/
def Obeys (F : SimpleGraph V) (md : ℕ → ℕ → ℕ) (r2 : Bool) : Prop :=
  (∀ x y, y ≠ x → (md (F.degree x) (F.degree y) = 1 → ¬ F.Adj x y) ∧
    (2 ≤ md (F.degree x) (F.degree y) → F.Adj x y)) ∧
  (r2 = true → ∀ x, F.degree x ≤ 2 → ∃ y, F.Adj x y ∧ 3 ≤ F.degree y)

lemma row_sound {n : ℕ} {md : ℕ → ℕ → ℕ} {r2 : Bool} {i0 K : ℕ} (hK : 0 < K)
    (hn : n ≤ 15) (hV : Fintype.card V = n) (hO : Obeys F md r2) (k : ℕ) :
    ∀ (i T : ℕ) (cl : Cls) (P : Finset V) (φ : V → ℕ), i + k = n → P.card = i →
    (∀ x ∈ P, φ x < i) → (∀ x ∈ P, ∀ y ∈ P, φ x = φ y → x = y) →
    (∀ x ∈ P, ∀ y ∈ P, F.Adj x y → Adj' T (φ x) (φ y)) → Desc F P φ cl Pᶜ →
    ∃ T', InCode F n T' ∧ ∃ r₀ < K, ∀ r < K, (r = r₀ ∨ i0 < i) → ∀ Q : Par,
      row Q ⟨md, r2, i0, K, r⟩ k i T cl = true → leaf Q T' = true := by
  induction k with
  | zero =>
    intro i T cl P φ hi hP h1 h2 h3 _
    have hPu : P = univ := (card_eq_iff_eq_univ P).mp (by omega)
    subst hPu
    refine ⟨T, ⟨φ, fun x y h => h2 x (mem_univ _) y (mem_univ _) h, fun x => ?_,
      fun x y h => h3 x (mem_univ _) y (mem_univ _) h⟩, 0, hK, fun r _ _ Q h => h⟩
    have := h1 x (mem_univ _)
    omega
  | succ k ih =>
    intro i T cl P φ hi hP h1 h2 h3 hD
    cases cl with
    | nil =>
      have h4 : Pᶜ.card = 0 := by rw [show Pᶜ = ∅ from hD, card_empty]
      rw [card_compl] at h4
      omega
    | cons w c s d tl =>
      obtain ⟨g1, g2, X, g3, g4, g5, g6⟩ := hD
      obtain ⟨x₀, hx₀⟩ := card_pos.mp (g4 ▸ g1)
      have h0 : x₀ ∉ P := mem_compl.mp (g3 hx₀)
      set φ' := Function.update φ x₀ i with hφ'
      have e0 : φ' x₀ = i := Function.update_self _ _ _
      have e1 : ∀ y ∈ P, φ y = φ' y := fun y hy =>
        (Function.update_of_ne (fun e => h0 (by rwa [e] at hy)) _ _).symm
      have hc0 := g5 x₀ hx₀
      -- the head class without `x₀`
      have hD' : Desc F P φ' (mk0 w c (s - 1) d tl) (Pᶜ.erase x₀) := by
        refine desc_mk0 (X := X.erase x₀) g2 (erase_subset_erase _ g3)
          (by rw [card_erase_of_mem hx₀, g4]) (fun x hx => ?_) ?_
        · have := g5 x (mem_of_mem_erase hx)
          exact ⟨fun y hy hxy => e1 y hy ▸ this.1 y hy hxy, this.2⟩
        · have : Pᶜ.erase x₀ \ X.erase x₀ = Pᶜ \ X := by
            ext y
            simp only [mem_sdiff, mem_erase, not_and]
            constructor
            · exact fun h => ⟨h.1.2, h.2 h.1.1⟩
            · exact fun h => ⟨⟨fun e => h.2 (e ▸ hx₀), h.1⟩, fun _ => h.2⟩
          rw [this]
          exact g6.congr e1
      have hneed : ((Pᶜ.erase x₀).filter (F.Adj x₀)).card = c := by
        rw [← hc0.2.1]
        congr 1
        ext y
        simp only [mem_filter, mem_erase, mem_compl, mem_sdiff, mem_neighborFinset]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.ne.symm, h.2⟩, h.1⟩⟩
      obtain ⟨cl', hD'', hK'⟩ := dist_sound (md := md d) h0 (by rw [e0]; omega)
        (fun y hy => hc0.2.2 ▸ hO.1 x₀ y hy) _ (by simp) hD' hneed
      have hcompl : (insert x₀ P)ᶜ = Pᶜ.erase x₀ := by ext y; simp
      obtain ⟨T', hT', r₀, hr₀, hrow⟩ := ih (i + 1) (ins i w T) cl' (insert x₀ P) φ' (by omega)
        (by rw [card_insert_of_notMem h0, hP])
        (fun x hx => by
          rcases mem_insert.mp hx with rfl | hx
          · omega
          · rw [← e1 x hx]; have := h1 x hx; omega)
        (fun x hx y hy hxy => by
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · rfl
          · rw [e0, ← e1 y hy'] at hxy; have := h1 y hy'; omega
          · rw [e0, ← e1 x hx'] at hxy; have := h1 x hx'; omega
          · rw [← e1 x hx', ← e1 y hy'] at hxy; exact h2 x hx' y hy' hxy)
        (fun x hx y hy hxy => by
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact absurd hxy (F.irrefl)
          · rw [e0, ← e1 y hy']; exact (adj'_ins T (by omega) g2 (hc0.1 y hy' hxy)).1
          · rw [e0, ← e1 x hx']; exact (adj'_ins T (by omega) g2 (hc0.1 x hx' hxy.symm)).2
          · rw [← e1 x hx', ← e1 y hy']; exact adj'_ins_of_adj' (h3 x hx' y hy' hxy))
        (hcompl ▸ hD'')
      have hstep : ∀ (Q : Par) r, (i = i0 → T % K = r) →
          row Q ⟨md, r2, i0, K, r⟩ (k + 1) i T (Cls.cons w c s d tl) = true →
          row Q ⟨md, r2, i0, K, r⟩ k (i + 1) (ins i w T) cl' = true := by
        intro Q r hr h
        change ifb (ifb (Nat.beq i i0) (ifb (Nat.beq (T % K) r) false true) false) true
          (ifb (ifb r2 (ifb (Nat.beq d 2) (small tl (Nat.beq w 0)) false) false) true
          (force s fun s => force c fun c => force (ins i w T) fun T' => force (2 ^ i) fun b =>
            dist b (md d) (mk0 w c (s - 1) d tl) c fun L =>
              row Q ⟨md, r2, i0, K, r⟩ k (i + 1) T' L)) = true at h
        simp only [ifb_eq, force_eq] at h
        have c1 : ¬ ((if Nat.beq i i0 = true then if Nat.beq (T % K) r = true then false else true
            else false) = true) := by
          split_ifs with a1 a2
          · simp
          · exact absurd (by rw [hr (Nat.eq_of_beq_eq_true a1)]; exact Nat.beq_refl r) a2
          · simp
        have c2 : ¬ ((if r2 = true then if Nat.beq d 2 = true then small tl (Nat.beq w 0)
            else false else false) = true) := by
          intro a
          split_ifs at a with a1 a2
          · obtain ⟨b1, b2⟩ := small_sound g6 a
            have hd2 : F.degree x₀ = 2 := by rw [hc0.2.2]; exact Nat.eq_of_beq_eq_true a2
            have hU : ∀ x ∉ P, F.degree x ≤ 2 := fun x hx => by
              by_cases hxX : x ∈ X
              · rw [(g5 x hxX).2.2, ← hc0.2.2, hd2]
              · exact b1 x (by simp [hx, hxX])
            obtain ⟨x, hx, hxP⟩ : ∃ x ∉ P, ∀ y ∈ P, ¬ F.Adj x y := by
              rcases b2 with b2 | ⟨x, hx, hxy⟩
              · refine ⟨x₀, h0, fun y hy hxy => ?_⟩
                have := hc0.1 y hy hxy
                rw [Nat.eq_of_beq_eq_true b2] at this
                simp at this
              · exact ⟨x, by simpa using (mem_sdiff.mp hx).1, hxy⟩
            obtain ⟨y, hxy, hy⟩ := hO.2 a1 x (hU x hx)
            have := hU y fun hyP => hxP y hyP hxy
            omega
        rw [ite_eq_right c1, ite_eq_right c2] at h
        have := hK' (fun L => row Q ⟨md, r2, i0, K, r⟩ k (i + 1) (ins i w T) L)
          (by rw [e0]; exact h)
        exact this
      by_cases hii : i = i0
      · refine ⟨T', hT', T % K, Nat.mod_lt _ hK, fun r hr hor Q h => ?_⟩
        refine hrow r hr (Or.inr (by omega)) Q (hstep Q r (fun _ => ?_) h)
        rcases hor with rfl | hor
        · rfl
        · omega
      · refine ⟨T', hT', r₀, hr₀, fun r hr hor Q h => ?_⟩
        refine hrow r hr (hor.imp id fun h => by omega) Q (hstep Q r (fun e => absurd e hii) h)

/-- The list `v` of pairs gives the numbers of vertices of each degree in `U`. -/
def Counts (F : SimpleGraph V) : List (ℕ × ℕ) → Finset V → Prop
  | [], U => U = ∅
  | a :: v, U => (U.filter (fun x => F.degree x = a.1)).card = a.2 ∧
      Counts F v (U.filter (fun x => F.degree x ≠ a.1))

lemma desc_start {v : List (ℕ × ℕ)} {U : Finset V} (h : Counts F v U) :
    Desc F ∅ φ (start v) U := by
  induction v generalizing U with
  | nil => exact h
  | cons a v ih =>
    refine desc_mk0 (X := U.filter (fun x => F.degree x = a.1)) (by norm_num) (filter_subset _ _)
      h.1 (fun x hx => ⟨by simp, ?_, (mem_filter.mp hx).2⟩) ?_
    · rw [sdiff_empty]; exact (mem_filter.mp hx).2
    · have : U \ U.filter (fun x => F.degree x = a.1) = U.filter (fun x => F.degree x ≠ a.1) := by
        ext x; simp only [mem_sdiff, mem_filter]; tauto
      rw [this]
      exact ih h.2

/-- The enumeration for the degrees `v` succeeds, possibly in several parts. -/
def Cert (n : ℕ) (L : List ℕ) (md : ℕ → ℕ → ℕ) (r2 : Bool) (v : List (ℕ × ℕ)) : Prop :=
  ∃ i0 K, 0 < K ∧ ∀ r < K, ∃ los hs, gen ⟨n, los, hs, L⟩ ⟨md, r2, i0, K, r⟩ v = true

/-- **Soundness of the enumeration.** -/
theorem cert_sound {n : ℕ} {L : List ℕ} {md : ℕ → ℕ → ℕ} {r2 : Bool} (hn0 : 0 < n)
    (hn : n ≤ 15) (hV : Fintype.card V = n) (hO : Obeys F md r2) {v : List (ℕ × ℕ)}
    (hv : Counts F v univ) (h : Cert n L md r2 v) (hF : ¬ SelfPacks F) :
    ∃ M ∈ L, InCode F n M := by
  obtain ⟨i0, K, hK, h⟩ := h
  obtain ⟨T, hT, r, hr, hrow⟩ := row_sound (i0 := i0) hK hn hV hO n 0 0 (start v) ∅
    (fun _ => 0) (by omega) rfl (by simp) (by simp) (by simp)
    (by rw [compl_empty]; exact desc_start hv)
  obtain ⟨los, hs, h⟩ := h r hr
  rcases leaf_sound (P := ⟨n, los, hs, L⟩) hn0 hn (hrow r hr (Or.inl rfl) _ h) with h1 | h1
  · exact absurd (selfPacks_of_inCode hV hT h1) hF
  · exact ⟨T, h1, hT⟩

lemma certs_of_gens {n : ℕ} {L los hs : List ℕ} {md : ℕ → ℕ → ℕ} {r2 : Bool} {i0 : ℕ}
    {vs : List (List (ℕ × ℕ))} (h : gens ⟨n, los, hs, L⟩ ⟨md, r2, i0, 1, 0⟩ vs = true) :
    ∀ v ∈ vs, Cert n L md r2 v := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    change ifb (gen _ _ v) (gens _ _ vs) false = true at h
    rw [ifb_eq] at h
    split_ifs at h with h1
    rw [List.forall_mem_cons]
    refine ⟨⟨i0, 1, one_pos, fun r hr => ⟨los, hs, ?_⟩⟩, ih h⟩
    obtain rfl : r = 0 := by omega
    exact h1

lemma certs_of_parts {n : ℕ} {L : List ℕ} {md : ℕ → ℕ → ℕ} {r2 : Bool} (i0 K : ℕ) (hK : 0 < K)
    {v : List (ℕ × ℕ)}
    (h : ∀ r < K, ∃ los hs, gens ⟨n, los, hs, L⟩ ⟨md, r2, i0, K, r⟩ [v] = true) :
    ∀ v' ∈ [v], Cert n L md r2 v' := by
  rw [List.forall_mem_singleton]
  refine ⟨i0, K, hK, fun r hr => ?_⟩
  obtain ⟨los, hs, h⟩ := h r hr
  refine ⟨los, hs, ?_⟩
  change ifb (gen _ _ v) true false = true at h
  rw [ifb_eq] at h
  split_ifs at h with h1
  exact h1

end ZakSelfEmbedding
