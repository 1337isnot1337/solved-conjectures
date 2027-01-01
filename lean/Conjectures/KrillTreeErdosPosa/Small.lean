import Conjectures.KrillTreeErdosPosa.Game
import Conjectures.KrillTreeErdosPosa.Partition
import Conjectures.KrillTreeErdosPosa.Rigid
import Mathlib.Data.Fin.VecNotation

/-!
# The property `RV` below the first `ω`-Erdős cardinal

If the partition relation holds for `lam`, there is a regular uncountable cardinal below `lam` such
that among that many smaller rayless rooted trees one embeds in a later one (`exists_RV_lt`). The
cardinal is the first term of a shift-invariant sequence, which plays the part of the least ordinal
moved by an elementary shift.
-/

universe u

namespace KrillTreeErdosPosa

open Set Cardinal Order Forest

section Push

variable {V α : Type u}

open Classical in
/-- Transport a forest along an injection. The points outside the range become roots. -/
noncomputable def push (T : Forest V) (j : V ↪ α) : Forest α where
  par x := if h : ∃ v, j v = x then j (T.par h.choose) else x
  lev x := if h : ∃ v, j v = x then T.lev h.choose else 0
  par_root x h := by
    by_cases hx : ∃ v, j v = x
    · simp only [hx, ↓reduceDIte] at h ⊢
      rw [T.par_root _ h, hx.choose_spec]
    · simp only [hx, ↓reduceDIte]
  lev_par x h := by
    by_cases hx : ∃ v, j v = x
    · simp only [hx, ↓reduceDIte] at h ⊢
      have h1 : ∃ v, j v = j (T.par hx.choose) := ⟨_, rfl⟩
      simp only [h1, ↓reduceDIte]
      rw [j.injective h1.choose_spec]
      exact T.lev_par _ h
    · simp only [hx, ↓reduceDIte] at h
      exact absurd rfl h

variable {T : Forest V} {j : V ↪ α}

theorem push_par (v : V) : (push T j).par (j v) = j (T.par v) := by
  have h : ∃ w, j w = j v := ⟨v, rfl⟩
  simp only [push, h, ↓reduceDIte]
  rw [j.injective h.choose_spec]

theorem push_lev (v : V) : (push T j).lev (j v) = T.lev v := by
  have h : ∃ w, j w = j v := ⟨v, rfl⟩
  simp only [push, h, ↓reduceDIte]
  rw [j.injective h.choose_spec]

theorem push_par_lt [LinearOrder α] {b : α} (hj : ∀ v, j v < b) {x : α} (hx : x < b) :
    (push T j).par x < b := by
  by_cases h : ∃ v, j v = x
  · obtain ⟨v, rfl⟩ := h
    rw [push_par]; exact hj _
  · simpa only [push, h, ↓reduceDIte] using hx

theorem push_desc {v : V} {x : α} (h : (push T j).Desc (j v) x) : ∃ w, j w = x ∧ T.Desc v w := by
  refine Desc.rec_child (T := push T j) (v := j v) (P := fun x => ∃ w, j w = x ∧ T.Desc v w)
    ⟨v, rfl, T.desc_refl v⟩ ?_ x h
  rintro x hx hne ⟨w, hw, hvw⟩
  have hc := hx.child hne
  by_cases h' : ∃ w, j w = x
  · obtain ⟨w', rfl⟩ := h'
    rw [push_par] at hw
    rw [j.injective hw] at hvw
    exact ⟨w', rfl, hvw.trans (T.desc_par w')⟩
  · exact absurd (by simp only [push, h', ↓reduceDIte]) hc.1

theorem isBranchMap_push (T : Forest V) (j : V ↪ α) (v : V) :
    IsBranchMap T v (push T j) (j v) j :=
  ⟨rfl, fun x hx hne => ⟨by rw [push_lev]; exact (hx.child hne).1, push_par x⟩,
    fun _ _ _ _ h => j.injective h⟩

theorem push_bLe (T : Forest V) (j : V ↪ α) (v : V) : BLe (push T j) (j v) T v :=
  (isBranchMap_push T j v).exists_inverse fun y hy => by
    obtain ⟨w, hw, hw'⟩ := push_desc hy
    exact ⟨w, hw', hw⟩

end Push

section Main

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

/-- `d` is the supremum of a shorter sequence. -/
def Sing (d : α) : Prop :=
  ∃ (b : α) (g : α → α), b < d ∧ (∀ x < b, g x < d) ∧ ∀ z < d, ∃ x < b, z ≤ g x

/-- There is a sequence of length `d` of trees on proper initial segments of `d` without `a < a'` such
that the tree with number `a` embeds in the one with number `a'`. -/
def BadSeq (d : α) : Prop :=
  ∃ (F : α → Forest α) (t b : α → α), (∀ a < d, b a < d ∧ t a < b a ∧
    (∀ x < b a, (F a).par x < b a) ∧ ∀ x, (F a).Desc (t a) x → x < b a) ∧
      ∀ a a', a < a' → a' < d → ¬ BLe (F a) (t a) (F a') (t a')

/-- There is a point that is not singular, has no bad sequence, and has more than `ω`
predecessors. -/
theorem exists_good_point (hα : ErdosProp α) :
    ∃ d : α, ¬ Sing d ∧ ¬ BadSeq d ∧ Ordinal.omega0 < Ordinal.typein (· < · : α → α → Prop) d := by
  classical
  -- choose all the witnesses
  have h1 : ∀ d : α, ∃ (b : α) (g : α → α), Sing d →
      b < d ∧ (∀ x < b, g x < d) ∧ ∀ z < d, ∃ x < b, z ≤ g x := fun d => by
    by_cases h : Sing d
    · obtain ⟨b, g, h⟩ := h; exact ⟨b, g, fun _ => h⟩
    · exact ⟨d, id, fun h' => absurd h' h⟩
  choose b₁ g₁ h1 using h1
  have h2 : ∀ p q : α, ∃ ξ, Sing q → p < q → ξ < b₁ q ∧ p ≤ g₁ q ξ := fun p q => by
    by_cases h : Sing q ∧ p < q
    · obtain ⟨ξ, hξ, hξ'⟩ := (h1 q h.1).2.2 p h.2
      exact ⟨ξ, fun _ _ => ⟨hξ, hξ'⟩⟩
    · exact ⟨p, fun h' h'' => absurd ⟨h', h''⟩ h⟩
  choose w h2 using h2
  have h3 : ∀ d : α, ∃ (F : α → Forest α) (t b : α → α), BadSeq d → (∀ a < d, b a < d ∧ t a < b a ∧
      (∀ x < b a, (F a).par x < b a) ∧ ∀ x, (F a).Desc (t a) x → x < b a) ∧
        ∀ a a', a < a' → a' < d → ¬ BLe (F a) (t a) (F a') (t a') := fun d => by
    by_cases h : BadSeq d
    · obtain ⟨F, t, b, h⟩ := h; exact ⟨F, t, b, fun _ => h⟩
    · exact ⟨fun _ => ⟨id, fun _ => 0, fun _ _ => rfl, fun _ h => absurd rfl h⟩, id, id,
        fun h' => absurd h' h⟩
  choose F t b h3 using h3
  let Same : α → α → α → α → Prop := fun p q a ξ =>
    (F p a).par ξ = (F q a).par ξ ∧ (F p a).lev ξ = (F q a).lev ξ
  let Agr : α → α → α → Prop := fun p q a =>
    t p a = t q a ∧ b p a = b q a ∧ ∀ ξ < b p a, Same p q a ξ
  have h4 : ∀ p q : α, ∃ a, (¬ ∀ a < p, Agr p q a) → a < p ∧ ¬ Agr p q a := fun p q => by
    by_cases h : ∀ a < p, Agr p q a
    · exact ⟨p, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨a, ha⟩ := h
      exact ⟨a, fun _ => ha⟩
  choose A h4 using h4
  have h5 : ∀ p q a : α, ∃ ξ, (¬ ∀ ξ < b p a, Same p q a ξ) → ξ < b p a ∧ ¬ Same p q a ξ :=
    fun p q a => by
      by_cases h : ∀ ξ < b p a, Same p q a ξ
      · exact ⟨p, fun h' => absurd h h'⟩
      · simp only [not_forall] at h
        obtain ⟨ξ, hξ, h⟩ := h
        exact ⟨ξ, fun _ => ⟨hξ, h⟩⟩
  choose X h5 using h5
  -- the sequence
  let r : (ℕ → α) → (Σ _ : α × α, α) := fun x => ⟨(x 1, x 0), t (x 1) (x 0)⟩
  let U : Forest (Σ _ : α × α, α) := Forest.sigma fun i => F i.1 i.2
  have hr : FinDep r := (finDep_eval 0).map₂ (finDep_eval 1)
    fun p q => (⟨(q, p), t q p⟩ : Σ _ : α × α, α)
  obtain ⟨_, _⟩ := exists_wellFoundedLT (Σ _ : α × α, α)
  obtain ⟨P, hP, hPr⟩ := exists_family_bLe U r hr
  let tp : α → Ordinal.{u} := Ordinal.typein (· < ·)
  let R : Fin 3 ⊕ ℕ ⊕ ℕ ⊕ Unit → α → α → Prop := Sum.elim
    ![fun p _ => Sing p, fun p _ => BadSeq p, fun p q => ∀ a < p, Agr p q a]
    (Sum.elim (fun n p _ => tp p = n) (Sum.elim
      (fun n p q => (F p (A p q)).lev (X p q (A p q)) = n) fun _ p _ => tp p = Ordinal.omega0))
  let C : Fin 8 → α → α → α := ![fun p _ => b₁ p, w, fun p q => g₁ p (w p q), A,
    fun p q => t p (A p q), fun p q => b p (A p q), fun p q => X p q (A p q),
    fun p q => (F p (A p q)).par (X p q (A p q))]
  obtain ⟨y, hy, hinv, hcon⟩ := exists_descent_of_erdosProp hα
    (Sum.elim (fun i x => R i (x 0) (x 1)) P)
    (by
      rintro (i | i)
      · exact (finDep_eval 0).map₂ (finDep_eval 1) (R i)
      · exact hP i)
    (fun j x => C j (x 0) (x 1)) fun j => (finDep_eval 0).map₂ (finDep_eval 1) (C j)
  have hR : ∀ i, R i (y 1) (y 2) ↔ R i (y 0) (y 1) := fun i => hinv (.inl i) 1
  have hC : ∀ j, C j (y 0) (y 1) < y 0 → C j (y 1) (y 2) = C j (y 0) (y 1) := fun j h =>
    hcon j 0 (by simpa using h) 1
  have h01 : y 0 < y 1 := hy Nat.zero_lt_one
  have h12 : y 1 < y 2 := hy (Nat.lt_succ_self 1)
  refine ⟨y 0, fun hs => ?_, fun hs => ?_, ?_⟩
  · -- the point is regular
    have hs1 : Sing (y 1) := (hR (.inl 0)).2 hs
    obtain ⟨e1, e2, -⟩ := h1 _ hs
    have e3 : b₁ (y 1) = b₁ (y 0) := hC 0 e1
    obtain ⟨e4, e5⟩ := h2 _ _ hs1 h01
    rw [e3] at e4
    have e6 : w (y 1) (y 2) = w (y 0) (y 1) := hC 1 (e4.trans e1)
    have e7 : g₁ (y 1) (w (y 1) (y 2)) = g₁ (y 0) (w (y 0) (y 1)) := hC 2 (e2 _ e4)
    rw [e6] at e7
    rw [e7] at e5
    exact (e2 _ e4).not_ge e5
  · -- there is no bad sequence
    have hs1 : BadSeq (y 1) := (hR (.inl 1)).2 hs
    have hs2 : BadSeq (y 2) := (hinv (.inl (.inl 1)) 2).2 hs
    have hagr : ∀ a < y 0, Agr (y 0) (y 1) a := by
      by_contra hn
      have hn1 : ¬ ∀ a < y 1, Agr (y 1) (y 2) a := fun h => hn ((hR (.inl 2)).1 h)
      obtain ⟨e1, e2⟩ := h4 _ _ hn
      have e3 : A (y 1) (y 2) = A (y 0) (y 1) := hC 3 e1
      obtain ⟨f1, f2, f3, -⟩ := (h3 _ hs).1 _ e1
      have e4 := hC 4 (f2.trans f1)
      have e5 := hC 5 f1
      change t (y 1) (A (y 1) (y 2)) = t (y 0) (A (y 0) (y 1)) at e4
      change b (y 1) (A (y 1) (y 2)) = b (y 0) (A (y 0) (y 1)) at e5
      rw [e3] at e4 e5
      have hn2 : ¬ ∀ ξ < b (y 0) (A (y 0) (y 1)), Same (y 0) (y 1) (A (y 0) (y 1)) ξ :=
        fun h => e2 ⟨e4.symm, e5.symm, h⟩
      obtain ⟨g1, g2⟩ := h5 _ _ _ hn2
      have e6 := hC 6 (g1.trans f1)
      have e7 := hC 7 ((f3 _ g1).trans f1)
      change X (y 1) (y 2) (A (y 1) (y 2)) = X (y 0) (y 1) (A (y 0) (y 1)) at e6
      change (F (y 1) (A (y 1) (y 2))).par (X (y 1) (y 2) (A (y 1) (y 2))) =
        (F (y 0) (A (y 0) (y 1))).par (X (y 0) (y 1) (A (y 0) (y 1))) at e7
      have e8 : (F (y 1) (A (y 1) (y 2))).lev (X (y 1) (y 2) (A (y 1) (y 2))) =
        (F (y 0) (A (y 0) (y 1))).lev (X (y 0) (y 1) (A (y 0) (y 1))) :=
        (hR (.inr (.inr (.inl _)))).2 rfl
      rw [e6, e3] at e7 e8
      exact g2 ⟨e7.symm, e8.symm⟩
    have hagr1 : ∀ a < y 1, Agr (y 1) (y 2) a := (hR (.inl 2)).2 hagr
    obtain ⟨k1, k2, k3⟩ := hagr1 _ h01
    have hb : BLe U ⟨(y 1, y 0), t (y 1) (y 0)⟩ U ⟨(y 2, y 1), t (y 2) (y 1)⟩ :=
      hPr y fun i n => hinv (.inr i) n
    have hb1 : BLe (F (y 1) (y 0)) (t (y 1) (y 0)) (F (y 2) (y 1)) (t (y 2) (y 1)) :=
      BLe.of_sigma (T := fun i : α × α => F i.1 i.2) hb
    have hid : BLe (F (y 2) (y 0)) (t (y 2) (y 0)) (F (y 1) (y 0)) (t (y 1) (y 0)) := by
      have hlt := ((h3 _ hs2).1 _ (h01.trans h12)).2.2.2
      refine ⟨id, k1.symm, fun x hx hne => ?_, fun _ _ _ _ h => h⟩
      obtain ⟨m1, m2⟩ := k3 x (k2 ▸ hlt x hx)
      exact ⟨by rw [id, m2]; exact (hx.child hne).1, m1⟩
    exact (h3 _ hs2).2 _ _ h01 h12 (hid.trans hb1)
  · -- there are more than `ω` predecessors
    have hlt : tp (y 0) < tp (y 1) := (Ordinal.typein_lt_typein (· < ·)).2 h01
    by_contra hle
    rw [not_lt] at hle
    rcases hle.lt_or_eq with h | h
    · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 h
      have := (hR (.inr (.inl n))).2 hn
      exact hlt.ne (hn.trans this.symm)
    · have := (hR (.inr (.inr (.inr ())))).2 h
      exact hlt.ne (h.trans this.symm)

/-- A point that is not singular and has more than `ω` predecessors gives a regular cardinal. -/
theorem isRegular_of_not_sing {d : α} (hd : ¬ Sing d)
    (hω : Ordinal.omega0 < Ordinal.typein (· < · : α → α → Prop) d) :
    (#(Iio d)).IsRegular ∧ ℵ₀ < #(Iio d) ∧
      Ordinal.typein (· < · : α → α → Prop) d = (#(Iio d)).ord := by
  have hty : Ordinal.type (α := Iio d) (· < ·) = Ordinal.typein (· < · : α → α → Prop) d := rfl
  obtain ⟨s, hs, hs'⟩ := Ordinal.exists_ord_cof_eq (Iio d)
  have h1 : Ordinal.typein (· < · : α → α → Prop) d ≤ (cof (Iio d)).ord := by
    by_contra h
    rw [not_le] at h
    obtain ⟨b, hb⟩ := Ordinal.typein_surj (· < · : α → α → Prop)
      (h.trans (Ordinal.typein_lt_type _ d))
    have hbd : b < d := (Ordinal.typein_lt_typein (· < ·)).1 (hb ▸ h)
    have hiso : Ordinal.type (α := Iio b) (· < ·) = Ordinal.type (α := s) (· < ·) :=
      hb.trans hs'.symm
    obtain ⟨φ⟩ := Ordinal.type_eq.1 hiso
    classical
    refine hd ⟨b, fun x => if hx : x < b then (φ ⟨x, hx⟩).1.1 else x, hbd, fun x hx => ?_,
      fun z hz => ?_⟩
    · simp only [hx, ↓reduceDIte]
      exact (φ ⟨x, hx⟩).1.2
    · obtain ⟨c, hc, hzc⟩ := hs ⟨z, hz⟩
      obtain ⟨⟨x, hx⟩, hx'⟩ := φ.surjective ⟨c, hc⟩
      have hx1 : x < b := hx
      refine ⟨x, hx1, ?_⟩
      simp only [hx1, ↓reduceDIte]
      rw [hx']
      exact hzc
  have h2 : (#(Iio d)).ord ≤ Ordinal.typein (· < · : α → α → Prop) d := by
    rw [← hty]; exact ord_le_type _
  have h3 : cof (Iio d) ≤ #(Iio d) := cof_le_cardinalMk _
  have h4 : Ordinal.typein (· < · : α → α → Prop) d = (#(Iio d)).ord :=
    le_antisymm (h1.trans (ord_le_ord.2 h3)) h2
  have h5 : cof (Iio d) = #(Iio d) := le_antisymm h3 (ord_le_ord.1 (h4 ▸ h1))
  have h6 : ℵ₀ ≤ #(Iio d) := by
    rw [← ord_le_ord, ← h4, ord_aleph0]; exact hω.le
  refine ⟨⟨h6, ?_⟩, lt_of_le_of_ne h6 fun h => ?_, h4⟩
  · rw [← h5, Order.cof_ord_cof]
  · rw [h4, ← h, ord_aleph0] at hω
    exact hω.false

end Main

/-- If the partition relation holds for `lam`, some smaller regular uncountable cardinal has the
property `RV`. -/
theorem exists_RV_lt {lam : Cardinal.{u}} (h : Arrow lam) :
    ∃ ρ < lam, ℵ₀ < ρ ∧ ρ.IsRegular ∧ RV' ρ := by
  have hα : ErdosProp lam.ord.ToType := arrow_mk.1 (by rwa [mk_ord_toType])
  obtain ⟨d, hd, hbad, hω⟩ := exists_good_point hα
  obtain ⟨hreg, hunc, hty⟩ := isRegular_of_not_sing hd hω
  have hlt : #(Iio d) < lam := by
    have := mk_Iio_lt d (by simp)
    rwa [mk_ord_toType] at this
  refine ⟨#(Iio d), hlt, hunc, hreg, ?_⟩
  by_contra hRV
  unfold RV' at hRV
  push Not at hRV
  obtain ⟨G, hG, hG'⟩ := hRV
  have hiso : Ordinal.type (α := Iio d) (· < ·) =
      Ordinal.type (α := (#(Iio d)).ord.ToType) (· < ·) := by
    rw [Ordinal.type_toType]; exact hty
  obtain ⟨φ⟩ := Ordinal.type_eq.1 hiso
  -- put each tree on an initial segment
  have hb : ∀ a : Iio d, ∃ b < d, Nonempty (RT.V (G (φ a)) ↪ Iio b) := by
    intro a
    have h1 : (#(RT.V (G (φ a)))).ord < Ordinal.typein (· < · : lam.ord.ToType → _ → Prop) d := by
      rw [hty]; exact ord_lt_ord.2 (hG _)
    obtain ⟨b, hb⟩ := Ordinal.typein_surj (· < · : lam.ord.ToType → _ → Prop)
      (h1.trans (Ordinal.typein_lt_type _ d))
    refine ⟨b, (Ordinal.typein_lt_typein (· < ·)).1 (hb ▸ h1), ?_⟩
    have h2 := congrArg Ordinal.card hb
    rw [Ordinal.card_typein, card_ord] at h2
    exact (Cardinal.eq.1 h2.symm).map Equiv.toEmbedding
  choose b hb j using hb
  let j' : ∀ a : Iio d, RT.V (G (φ a)) ↪ lam.ord.ToType := fun a =>
    (j a).some.trans (Function.Embedding.subtype _)
  have hj' : ∀ a v, j' a v < b a := fun a v => ((j a).some v).2
  classical
  refine hbad ⟨fun a => if ha : a < d then push (RT.forest (G (φ ⟨a, ha⟩))) (j' ⟨a, ha⟩) else
      ⟨id, fun _ => 0, fun _ _ => rfl, fun _ h => absurd rfl h⟩,
    fun a => if ha : a < d then j' ⟨a, ha⟩ (RT.root _) else a,
    fun a => if ha : a < d then b ⟨a, ha⟩ else a, fun a ha => ?_, fun a a' haa ha' hle => ?_⟩
  · simp only [ha, ↓reduceDIte]
    refine ⟨hb _, hj' _ _, fun x hx => push_par_lt (hj' _) hx, fun x hx => ?_⟩
    obtain ⟨w, rfl, -⟩ := push_desc hx
    exact hj' _ _
  · have ha := haa.trans ha'
    simp only [ha, ha', ↓reduceDIte] at hle
    refine hG' (φ ⟨a, ha⟩) (φ ⟨a', ha'⟩) (φ.map_rel_iff.2 haa) (RT.bLe_iff.1 ?_)
    exact (BLe.trans ⟨_, isBranchMap_push _ _ _⟩ hle).trans (push_bLe _ _ _)

end KrillTreeErdosPosa
