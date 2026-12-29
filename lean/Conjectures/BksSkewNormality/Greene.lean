import Conjectures.BksSkewNormality.Insertion

/-!
# Greene's theorem

A family of `k` disjoint weakly increasing subsequences of a word is a partial colouring of its
positions with `k` colours whose colour classes are weakly increasing.  The largest number of
coloured positions is invariant under the Knuth relations, and on the column reading word of a
semistandard tableau it is the number of cells in the first `k` rows.
-/

open SaganWilsonPlacticStability (KEq Knuth cnt cnt_cons cnt_append IsColumn IsTableau)

namespace BksSkewNormality

/-- Every colour class is weakly increasing. -/
def Mono {k : ℕ} (L : List (ℕ × Option (Fin k))) : Prop :=
  L.Pairwise fun a b => ∀ c, a.2 = some c → b.2 = some c → a.1 ≤ b.1

/-- The number of coloured positions. -/
def size {k : ℕ} (L : List (ℕ × Option (Fin k))) : ℕ := L.countP fun a => a.2.isSome

/-- `Gr k w N`: some `k` disjoint weakly increasing subsequences of `w` have `N` letters in all. -/
def Gr (k : ℕ) (w : List ℕ) (N : ℕ) : Prop :=
  ∃ L : List (ℕ × Option (Fin k)), L.map Prod.fst = w ∧ Mono L ∧ size L = N

/-- Exchange two colours. -/
def recol {k : ℕ} (c d : Fin k) (L : List (ℕ × Option (Fin k))) : List (ℕ × Option (Fin k)) :=
  L.map fun a => (a.1, a.2.map (Equiv.swap c d))

theorem size_recol {k : ℕ} (c d : Fin k) (L : List (ℕ × Option (Fin k))) :
    size (recol c d L) = size L := by
  simp [size, recol, List.countP_map, Function.comp_def]

theorem fst_recol {k : ℕ} (c d : Fin k) (L : List (ℕ × Option (Fin k))) :
    (recol c d L).map Prod.fst = L.map Prod.fst := by
  simp [recol, Function.comp_def]

theorem mono_recol {k : ℕ} (c d : Fin k) {L : List (ℕ × Option (Fin k))} (h : Mono L) :
    Mono (recol c d L) := by
  refine List.pairwise_map.2 (h.imp fun {a b} hab e ha hb => ?_)
  obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.1 hb
  obtain rfl : x = y := (Equiv.swap c d).injective (hx'.trans hy'.symm)
  exact hab x hx hy

theorem mono_append {k : ℕ} {A B : List (ℕ × Option (Fin k))} : Mono (A ++ B) ↔
    Mono A ∧ Mono B ∧ ∀ a ∈ A, ∀ b ∈ B, ∀ c, a.2 = some c → b.2 = some c → a.1 ≤ b.1 :=
  List.pairwise_append

theorem mem_recol {k : ℕ} {c d : Fin k} {L : List (ℕ × Option (Fin k))} {b : ℕ × Option (Fin k)}
    {e : Fin k} (hb : b ∈ recol c d L) (he : b.2 = some e) :
    ∃ b' ∈ L, b'.1 = b.1 ∧ b'.2 = some (Equiv.swap c d e) := by
  obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
  obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.1 he
  exact ⟨b', hb', rfl, by rw [hx, ← hx', Equiv.swap_apply_self]⟩

/-- Replace three letters in the middle, keeping the outer colours or exchanging two colours after
them. -/
theorem gr_middle {k : ℕ} {A M B M' : List (ℕ × Option (Fin k))} {u v w : List ℕ} {N : ℕ}
    (hA : A.map Prod.fst = u) (hB : B.map Prod.fst = w) (hM : M'.map Prod.fst = v)
    (h : Mono (A ++ M ++ B)) (hN : size (A ++ M ++ B) = N) (hs : size M' = size M)
    (hM' : Mono M')
    (h1 : ∀ m ∈ M', ∀ e, m.2 = some e → ∃ m₁ ∈ M, m₁.2 = some e ∧ m₁.1 ≤ m.1)
    (h2 : (∀ m ∈ M', ∀ e, m.2 = some e → ∃ m₁ ∈ M, m₁.2 = some e ∧ m.1 ≤ m₁.1) ∨
      ∃ c d, (∀ m ∈ M', ∀ e, m.2 = some e →
          ∃ m₁ ∈ M, m₁.2 = some (Equiv.swap c d e) ∧ m.1 ≤ m₁.1) ∧
        (∃ m ∈ M, ∃ m' ∈ M, m.2 = some c ∧ m'.2 = some d ∧ m.1 ≤ m'.1) ∧
        (∃ m ∈ M, ∃ m' ∈ M, m.2 = some d ∧ m'.2 = some c ∧ m.1 ≤ m'.1)) :
    Gr k (u ++ v ++ w) N := by
  rw [mono_append, mono_append] at h
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := h
  have b1 : Mono (A ++ M') := mono_append.2 ⟨a1, hM', fun a ha m hm e e1 e2 => by
    obtain ⟨m₁, hm₁, e3, e4⟩ := h1 m hm e e2
    exact (a3 a ha m₁ hm₁ e e1 e3).trans e4⟩
  rcases h2 with h2 | ⟨c, d, h2, ⟨m, hm, m', hm', hc, hd, hle⟩, ⟨l, hl, l', hl', hd', hc', hle'⟩⟩
  · refine ⟨A ++ M' ++ B, by simp [hA, hB, hM], mono_append.2 ⟨b1, a4, fun a ha b hb e e1 e2 => ?_⟩,
      by rw [← hN]; simp only [size, List.countP_append] at hs ⊢; omega⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact a5 a (by simp [ha]) b hb e e1 e2
    · obtain ⟨m₁, hm₁, e3, e4⟩ := h2 a ha e e1
      exact e4.trans (a5 m₁ (by simp [hm₁]) b hb e e3 e2)
  · refine ⟨A ++ M' ++ recol c d B, by simp [hA, hM, fst_recol, hB],
      mono_append.2 ⟨b1, mono_recol c d a4, fun a ha b hb e e1 e2 => ?_⟩, ?_⟩
    · obtain ⟨b', hb', f1, f2⟩ := mem_recol hb e2
      rw [← f1]
      rcases List.mem_append.1 ha with ha | ha
      · by_cases hec : e = c
        · subst hec
          rw [Equiv.swap_apply_left] at f2
          exact (a3 a ha m hm _ e1 hc).trans (hle.trans (a5 m' (by simp [hm']) b' hb' _ hd f2))
        · by_cases hed : e = d
          · subst hed
            rw [Equiv.swap_apply_right] at f2
            exact (a3 a ha l hl _ e1 hd').trans (hle'.trans (a5 l' (by simp [hl']) b' hb' _ hc' f2))
          · rw [Equiv.swap_apply_of_ne_of_ne hec hed] at f2
            exact a5 a (by simp [ha]) b' hb' e e1 f2
      · obtain ⟨m₁, hm₁, e3, e4⟩ := h2 a ha e e1
        exact e4.trans (a5 m₁ (by simp [hm₁]) b' hb' _ e3 f2)
    · rw [← hN]
      have := size_recol c d B
      simp only [size, List.countP_append] at hs this ⊢; omega

theorem gr_split {k : ℕ} {u v w : List ℕ} {N : ℕ} (h : Gr k (u ++ v ++ w) N) :
    ∃ A M B : List (ℕ × Option (Fin k)), A.map Prod.fst = u ∧ M.map Prod.fst = v ∧
      B.map Prod.fst = w ∧ Mono (A ++ M ++ B) ∧ size (A ++ M ++ B) = N := by
  obtain ⟨L, h1, h2, h3⟩ := h
  obtain ⟨L', B, rfl, h4, h5⟩ := List.map_eq_append_iff.1 h1
  obtain ⟨A, M, rfl, h6, h7⟩ := List.map_eq_append_iff.1 h4
  exact ⟨A, M, B, h6, h7, h5, h2, h3⟩

theorem map_three {k : ℕ} {M : List (ℕ × Option (Fin k))} {a b c : ℕ}
    (h : M.map Prod.fst = [a, b, c]) : ∃ o₁ o₂ o₃, M = [(a, o₁), (b, o₂), (c, o₃)] := by
  match M, h with
  | [(_, o₁), (_, o₂), (_, o₃)], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨o₁, o₂, o₃, rfl⟩

theorem Gr.knuth {k : ℕ} {v w : List ℕ} {N : ℕ} (hk : Knuth v w) : Gr k v N ↔ Gr k w N := by
  cases hk with
  | first a b x y z hxy hyz =>
    constructor
    · intro h
      obtain ⟨A, M, B, hA, hM, hB, hm, hN⟩ := gr_split h
      obtain ⟨o₁, o₂, o₃, rfl⟩ := map_three hM
      have hMM := (mono_append.1 (mono_append.1 hm).1).2.1
      by_cases ho : ∃ c, o₁ = some c ∧ o₂ = some c
      · obtain ⟨c, rfl, rfl⟩ := ho
        cases o₃ with
        | none =>
          refine gr_middle hA hB (M' := [(z, none), (x, some c), (y, some c)]) rfl hm hN
            (by simp [size]) (by simp [Mono]; omega) (by simp; omega) (.inl (by simp; omega))
        | some d =>
          have hdc : d ≠ c := by rintro rfl; simp [Mono] at hMM; omega
          refine gr_middle hA hB (M' := [(z, some d), (x, some c), (y, some c)]) rfl hm hN
            (by simp [size]) (by simp [Mono, hdc.symm]; omega)
            (by simp [hdc, hdc.symm]; omega) (.inr ⟨c, d, by simp [hdc, hdc.symm]; omega,
              by simp [hdc, hdc.symm]; omega, by simp [hdc, hdc.symm]; omega⟩)
      · refine gr_middle hA hB (M' := [(z, o₂), (x, o₁), (y, o₃)]) rfl hm hN
          (by simp [size, List.countP_cons]; omega) ?_ (by simp; tauto) (.inl (by simp; tauto))
        simp [Mono] at hMM ho ⊢; aesop
    · intro h
      obtain ⟨A, M, B, hA, hM, hB, hm, hN⟩ := gr_split h
      obtain ⟨o₂, o₁, o₃, rfl⟩ := map_three hM
      have hMM := (mono_append.1 (mono_append.1 hm).1).2.1
      refine gr_middle hA hB (M' := [(x, o₁), (z, o₂), (y, o₃)]) rfl hm hN
          (by simp [size, List.countP_cons]; omega) ?_ (by simp; tauto) (.inl (by simp; tauto))
      simp [Mono] at hMM ⊢
      refine ⟨⟨fun _ _ _ => by omega, hMM.2⟩, hMM.1.2⟩
  | second a b x y z hxy hyz =>
    constructor
    · intro h
      obtain ⟨A, M, B, hA, hM, hB, hm, hN⟩ := gr_split h
      obtain ⟨o₁, o₂, o₃, rfl⟩ := map_three hM
      have hMM := (mono_append.1 (mono_append.1 hm).1).2.1
      by_cases ho : ∃ c, o₂ = some c ∧ o₃ = some c
      · obtain ⟨c, rfl, rfl⟩ := ho
        cases o₁ with
        | none =>
          refine gr_middle hA hB (M' := [(y, some c), (z, some c), (x, none)]) rfl hm hN
            (by simp [size]) (by simp [Mono]; omega) (by simp; omega) (.inl (by simp; omega))
        | some d =>
          have hdc : d ≠ c := by rintro rfl; simp [Mono] at hMM; omega
          refine gr_middle hA hB (M' := [(y, some d), (z, some d), (x, some c)]) rfl hm hN
            (by simp [size]) (by simp [Mono, hdc.symm]; omega)
            (by simp [hdc, hdc.symm]; omega) (.inr ⟨c, d, by simp [hdc, hdc.symm]; omega,
              by simp [hdc, hdc.symm]; omega, by simp [hdc, hdc.symm]; omega⟩)
      · refine gr_middle hA hB (M' := [(y, o₁), (z, o₃), (x, o₂)]) rfl hm hN
          (by simp [size, List.countP_cons]; omega) ?_ (by simp; tauto) (.inl (by simp; tauto))
        simp [Mono] at hMM ho ⊢; aesop
    · intro h
      obtain ⟨A, M, B, hA, hM, hB, hm, hN⟩ := gr_split h
      obtain ⟨o₁, o₃, o₂, rfl⟩ := map_three hM
      have hMM := (mono_append.1 (mono_append.1 hm).1).2.1
      refine gr_middle hA hB (M' := [(y, o₁), (x, o₂), (z, o₃)]) rfl hm hN
          (by simp [size, List.countP_cons]; omega) ?_ (by simp; tauto) (.inl (by simp; tauto))
      simp [Mono] at hMM ⊢
      refine ⟨⟨hMM.1.2, hMM.1.1⟩, fun _ _ _ => by omega⟩

theorem Gr.keq {k : ℕ} {v w : List ℕ} {N : ℕ} (hk : KEq v w) : Gr k v N ↔ Gr k w N := by
  induction hk with
  | rel _ _ h => exact Gr.knuth h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

/-! ## The value on a tableau -/

/-- The number of cells in the first `k` rows. -/
def top (P : List (List ℕ)) (k : ℕ) : ℕ := (P.map fun C => min k C.length).sum

theorem size_append {k : ℕ} (A B : List (ℕ × Option (Fin k))) :
    size (A ++ B) = size A + size B := by simp [size]

theorem size_column_le {k : ℕ} {L : List (ℕ × Option (Fin k))} (hL : Mono L)
    (hC : IsColumn (L.map Prod.fst)) : size L ≤ min k L.length := by
  refine le_min ?_ List.countP_le_length
  have h1 : (L.filterMap Prod.snd).Nodup := by
    refine List.pairwise_filterMap.2 ((hL.and (List.pairwise_map.1 hC)).imp ?_)
    rintro a b ⟨h1, h2⟩ c hc d hd rfl
    have := h1 c hc hd
    have h2 : b.1 < a.1 := h2
    omega
  have h2 : (L.filterMap Prod.snd).length = size L := by
    rw [List.length_filterMap_eq_countP]; rfl
  rw [← h2]
  simpa using h1.length_le_card

theorem size_le_top {k : ℕ} {P : List (List ℕ)} (hP : ∀ C ∈ P, IsColumn C)
    {L : List (ℕ × Option (Fin k))} (h1 : L.map Prod.fst = P.flatten) (hL : Mono L) :
    size L ≤ top P k := by
  induction P generalizing L with
  | nil => simp at h1; subst h1; simp [size]
  | cons C P ih =>
    rw [List.flatten_cons] at h1
    obtain ⟨A, B, rfl, h2, h3⟩ := List.map_eq_append_iff.1 h1
    obtain ⟨m1, m2, _⟩ := mono_append.1 hL
    have e1 := size_column_le m1 (by rw [h2]; exact hP C (by simp))
    have e2 := ih (fun D hD => hP D (by simp [hD])) h3 m2
    have e3 : A.length = C.length := by rw [← h2]; simp
    rw [size_append]
    simp only [top, List.map_cons, List.sum_cons] at e2 ⊢
    rw [e3] at e1; omega

/-- Colour the cells of a column in the first `k` rows by the row index. -/
def colr (k : ℕ) : List ℕ → List (ℕ × Option (Fin k))
  | [] => []
  | x :: C => (x, if h : C.length < k then some ⟨C.length, h⟩ else none) :: colr k C

theorem fst_colr (k : ℕ) (C : List ℕ) : (colr k C).map Prod.fst = C := by
  induction C with
  | nil => rfl
  | cons x C ih => simp [colr, ih]

theorem size_colr (k : ℕ) (C : List ℕ) : size (colr k C) = min k C.length := by
  induction C with
  | nil => simp [colr, size]
  | cons x C ih =>
    simp only [size, colr, List.countP_cons, List.length_cons] at ih ⊢
    rw [ih]; split_ifs <;> simp_all <;> omega

theorem colr_cnt {k : ℕ} {C : List ℕ} (hC : IsColumn C) {a : ℕ × Option (Fin k)}
    (ha : a ∈ colr k C) {c : Fin k} (hc : a.2 = some c) :
    cnt C a.1 = c + 1 ∧ ∀ t < a.1, cnt C t ≤ c := by
  induction C with
  | nil => simp [colr] at ha
  | cons x C ih =>
    have hC' := List.pairwise_cons.1 hC
    rcases List.mem_cons.1 ha with rfl | ha
    · dsimp only at hc ⊢
      split_ifs at hc with h
      obtain rfl := Option.some.inj hc
      constructor
      · rw [cnt_cons, ite_eq_left le_rfl]
        congr 1
        exact List.countP_eq_length.2 fun e he => by
          have : e < x := hC'.1 e he
          simp; omega
      · intro t ht
        rw [cnt_cons, ite_eq_right (by omega)]
        exact List.countP_le_length
    · obtain ⟨h1, h2⟩ := ih hC'.2 ha
      have : a.1 < x := hC'.1 _ (by
        have := List.mem_map_of_mem (f := Prod.fst) ha; rwa [fst_colr] at this)
      constructor
      · rw [cnt_cons, ite_eq_right (by omega), h1]
      · intro t ht
        rw [cnt_cons, ite_eq_right (by omega)]; exact h2 t ht

theorem colr_lt {k : ℕ} {C : List ℕ} {a : ℕ × Option (Fin k)} (ha : a ∈ colr k C) {c : Fin k}
    (hc : a.2 = some c) : c.val < C.length := by
  induction C with
  | nil => simp [colr] at ha
  | cons x C ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · dsimp only at hc
      split_ifs at hc with h
      obtain rfl := Option.some.inj hc
      simp
    · have := ih ha; simp; omega

theorem mono_colr (k : ℕ) (C : List ℕ) : Mono (colr k C) := by
  induction C with
  | nil => exact List.Pairwise.nil
  | cons x C ih =>
    refine List.pairwise_cons.2 ⟨fun a ha c h1 h2 => ?_, ih⟩
    have := colr_lt ha h2
    dsimp only at h1
    split_ifs at h1 with h
    obtain rfl := Option.some.inj h1
    simp at this

theorem gr_top {P : List (List ℕ)} (hP : IsTableau P) (k : ℕ) : Gr k P.flatten (top P k) := by
  refine ⟨(P.map (colr k)).flatten, ?_, ?_, ?_⟩
  · induction P with
    | nil => rfl
    | cons C P ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, fst_colr]
      rw [ih ⟨fun D hD => hP.1 D (by simp [hD]), (List.pairwise_cons.1 hP.2).2⟩]
  · refine List.pairwise_flatten.2 ⟨fun l hl => ?_, List.pairwise_map.2 ?_⟩
    · obtain ⟨C, _, rfl⟩ := List.mem_map.1 hl; exact mono_colr k C
    · refine hP.2.imp_of_mem fun {C D} hC hD hCD a ha b hb c h1 h2 => ?_
      by_contra hlt
      have e1 := (colr_cnt (hP.1 C hC) ha h1).2 b.1 (by omega)
      have e2 := (colr_cnt (hP.1 D hD) hb h2).1
      have : cnt D b.1 ≤ cnt C b.1 := hCD b.1
      omega
  · induction P with
    | nil => rfl
    | cons C P ih =>
      simp only [List.map_cons, List.flatten_cons, size_append, size_colr]
      rw [ih ⟨fun D hD => hP.1 D (by simp [hD]), (List.pairwise_cons.1 hP.2).2⟩]
      simp [top]

/-- Greene's theorem: the largest total size of `k` disjoint weakly increasing subsequences is the
number of cells in the first `k` rows of the insertion tableau. -/
theorem greene {w : List ℕ} {P : List (List ℕ)} {q : List ℕ} (h : RS w P q) (k : ℕ) :
    IsGreatest {N | Gr k w N} (top P k) := by
  constructor
  · exact (Gr.keq h.keq).2 (gr_top h.tab.1 k)
  · intro N hN
    obtain ⟨L, h1, h2, h3⟩ := (Gr.keq h.keq).1 hN
    rw [← h3]; exact size_le_top h.tab.1.1 h1 h2

end BksSkewNormality
