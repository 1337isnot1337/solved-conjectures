import Mathlib
import Definitions.Def_Prove2MeDukesRevstack
import Theorems.Thm_Duk_key_free

set_option autoImplicit false
open Prove2MeDukesRevstack

namespace Duk
open Polynomial
noncomputable def E : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => X*(1-X)*derivative (E n) + C ((n:ℝ)+1) * X * E n

noncomputable def W (n : ℕ) : ℝ[X] := E n - E ((n-1)/2) * E (n/2)

def KEY (n : ℕ) : Prop := ∀ x : ℝ, x < 0 → (W n).eval x = 0 →
  |(E ((n-1)/2) * E (n/2+1)).eval x| <
  |(E (n+1) - E ((n-1)/2+1) * E (n/2) - E ((n-1)/2) * E (n/2+1)).eval x|

/-! analysis: series -/

/-! poles -/

/-! large t -/

/-! final estimates -/

/-! large t: products -/

/-! small t -/

/-! KEY -/

theorem key_all' (n : ℕ) (hn : 64 ≤ n) : KEY n := by
  intro x hx hW
  exact key_free E (by rw [E]) (fun m => by rw [E]) n hn x hx hW

/-! combinatorics -/

def Bf : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => False
  | c::w, x, y => (c = x ∧ y ∈ w) ∨ Bf w x y

theorem Bf_mem {w : List ℕ} {x y : ℕ} (h : Bf w x y) : x ∈ w ∧ y ∈ w := by
  induction w with
  | nil => exact absurd h (by simp [Bf])
  | cons c w ih =>
    rcases h with ⟨h1, h2⟩ | h
    · subst h1; exact ⟨by simp, by simp [h2]⟩
    · exact ⟨by simp [(ih h).1], by simp [(ih h).2]⟩

theorem Bf_append (u v : List ℕ) (x y : ℕ) :
    Bf (u ++ v) x y ↔ Bf u x y ∨ Bf v x y ∨ (x ∈ u ∧ y ∈ v) := by
  induction u with
  | nil => simp [Bf]
  | cons c u ih =>
    simp only [List.cons_append, Bf, ih, List.mem_append, List.mem_cons]
    constructor
    · rintro (⟨h1, h2 | h2⟩ | h | h | h)
      · tauto
      · exact Or.inr (Or.inr ⟨Or.inl h1.symm, h2⟩)
      all_goals tauto
    · rintro ((h | h) | h | ⟨h1 | h1, h2⟩)
      · tauto
      · tauto
      · tauto
      · exact Or.inl ⟨h1.symm, Or.inr h2⟩
      · tauto

theorem Bf_asymm {w : List ℕ} (hw : w.Nodup) {x y : ℕ} (h : Bf w x y) : ¬ Bf w y x := by
  induction w with
  | nil => exact absurd h (by simp [Bf])
  | cons c w ih =>
    rw [List.nodup_cons] at hw
    rintro (⟨h1, h2⟩ | h')
    · rcases h with ⟨h3, h4⟩ | h
      · subst h1; exact hw.1 h4
      · subst h1; exact hw.1 (Bf_mem h).2
    · rcases h with ⟨h3, h4⟩ | h
      · subst h3; exact hw.1 (Bf_mem h').2
      · exact ih hw.2 h h'

theorem Bf_total {w : List ℕ} {x y : ℕ} (hx : x ∈ w) (hy : y ∈ w) (hne : x ≠ y) :
    Bf w x y ∨ Bf w y x := by
  induction w with
  | nil => simp at hx
  | cons c w ih =>
    simp only [List.mem_cons] at hx hy
    simp only [Bf]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd (hx.trans hy.symm) hne
    · exact Or.inl (Or.inl ⟨hx.symm, hy⟩)
    · exact Or.inr (Or.inl ⟨hy.symm, hx⟩)
    · rcases ih hx hy with h | h <;> tauto

theorem foldl_max_spec (xs : List ℕ) : ∀ x : ℕ,
    xs.foldl max x ∈ x :: xs ∧ ∀ z ∈ x :: xs, z ≤ xs.foldl max x := by
  induction xs with
  | nil => intro x; simp
  | cons y ys ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih (max x y)
    simp only [List.foldl_cons]
    constructor
    · rcases List.mem_cons.1 h1 with h | h
      · rw [h]
        rcases max_choice x y with h' | h' <;> rw [h'] <;> simp
      · simp [h]
    · intro z hz
      have h0 := h2 (max x y) (by simp)
      simp only [List.mem_cons] at hz
      rcases hz with hz | hz | hz
      · subst hz; exact le_trans (le_max_left _ _) h0
      · subst hz; exact le_trans (le_max_right _ _) h0
      · exact h2 z (by simp [hz])

theorem takeW (M : ℕ) (T : List ℕ) : ∀ L : List ℕ, M ∉ L →
    (L ++ M :: T).takeWhile (fun z => decide (z ≠ M)) = L ∧
    (L ++ M :: T).dropWhile (fun z => decide (z ≠ M)) = M :: T := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons c L ih =>
    intro h
    simp only [List.mem_cons, not_or] at h
    have hc : c ≠ M := fun e => h.1 e.symm
    obtain ⟨h1, h2⟩ := ih h.2
    constructor
    · rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using hc), h1]
    · rw [List.cons_append, List.dropWhile_cons_of_pos (by simpa using hc), h2]

theorem revstack_split (k : ℕ) (w : List ℕ) (hw : w.Nodup) (hne : w ≠ []) :
    ∃ (M : ℕ) (L T : List ℕ), w = L ++ M :: T ∧ (∀ z ∈ L, z < M) ∧ (∀ z ∈ T, z < M) ∧
      revstack (k+1) w = revstack k T ++ revstack k L ++ [M] := by
  cases w with
  | nil => exact absurd rfl hne
  | cons x xs =>
    obtain ⟨h1, h2⟩ := foldl_max_spec xs x
    obtain ⟨L, T, hLT⟩ := List.append_of_mem h1
    generalize hM : xs.foldl max x = M at *
    have hnd := hw
    rw [hLT] at hnd
    have hnd2 := List.nodup_append.1 hnd
    have hML : M ∉ L := fun h => hnd2.2.2 M h M (by simp) rfl
    have hMT : M ∉ T := (List.nodup_cons.1 hnd2.2.1).1
    refine ⟨M, L, T, hLT, ?_, ?_, ?_⟩
    · intro z hz
      exact lt_of_le_of_ne (h2 z (by rw [hLT]; simp [hz])) (fun e => hML (e ▸ hz))
    · intro z hz
      exact lt_of_le_of_ne (h2 z (by rw [hLT]; simp [hz])) (fun e => hMT (e ▸ hz))
    · obtain ⟨t1, t2⟩ := takeW M T L hML
      have e : revstack (k+1) (x::xs) =
        revstack k (((x::xs).dropWhile (fun z => decide (z ≠ xs.foldl max x))).drop 1) ++
        revstack k ((x::xs).takeWhile (fun z => decide (z ≠ xs.foldl max x))) ++
        [xs.foldl max x] := rfl
      rw [e, hM, hLT, t1, t2]
      rfl

theorem revstack_main (k : ℕ) : ∀ w : List ℕ, w.Nodup → w.length ≤ k →
    (revstack k w).Perm w ∧
    ∀ x y, x < y → (Bf (revstack k w) y x ↔ ∃ z, y < z ∧ Bf w x z ∧ Bf w z y) := by
  induction k with
  | zero =>
    intro w _ hl
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨List.Perm.refl _, fun x y _ => by simp [revstack, Bf]⟩
  | succ k ih =>
    intro w hw hl
    by_cases hne : w = []
    · subst hne
      exact ⟨List.Perm.refl _, fun x y _ => by simp [revstack, Bf]⟩
    obtain ⟨M, L, T, rfl, hL, hT, hR⟩ := revstack_split k w hw hne
    have hnd2 := List.nodup_append.1 hw
    have hndL := hnd2.1
    have hndT := (List.nodup_cons.1 hnd2.2.1).2
    have hdis : ∀ z, z ∈ L → z ∈ T → False := fun z h1 h2 =>
      hnd2.2.2 z h1 z (by simp [h2]) rfl
    simp only [List.length_append, List.length_cons] at hl
    obtain ⟨pL, bL⟩ := ih L hndL (by omega)
    obtain ⟨pT, bT⟩ := ih T hndT (by omega)
    rw [hR]
    constructor
    · refine (List.Perm.append_right [M] (pT.append pL)).trans ?_
      refine (List.Perm.append_right [M] List.perm_append_comm).trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left L List.perm_append_comm
    · intro x y hxy
      have key : ∀ p q, Bf (L ++ M :: T) p q ↔
          Bf L p q ∨ ((M = p ∧ q ∈ T) ∨ Bf T p q) ∨ (p ∈ L ∧ (q = M ∨ q ∈ T)) := by
        intro p q
        rw [Bf_append]; simp [Bf]
      rw [Bf_append, Bf_append, bT x y hxy, bL x y hxy]
      simp only [key]
      constructor
      · rintro ((⟨z, h1, h2, h3⟩ | ⟨z, h1, h2, h3⟩ | ⟨h1, h2⟩) | h | ⟨h1, h2⟩)
        · exact ⟨z, h1, by tauto, by tauto⟩
        · exact ⟨z, h1, by tauto, by tauto⟩
        · have h1' := pT.mem_iff.1 h1
          have h2' := pL.mem_iff.1 h2
          exact ⟨M, hT y h1', by tauto, by tauto⟩
        · simp [Bf] at h
        · exfalso
          have hx : x = M := by simpa using h2
          have hy : y ∈ T ∨ y ∈ L := by
            rcases List.mem_append.1 h1 with h | h
            · exact Or.inl (pT.mem_iff.1 h)
            · exact Or.inr (pL.mem_iff.1 h)
          rcases hy with h | h
          · have := hT y h; omega
          · have := hL y h; omega
      · rintro ⟨z, h1, h2, h3⟩
        left
        have hyM : y ≤ M := by
          rcases h3 with h | (⟨_, h⟩ | h) | ⟨_, h | h⟩
          · exact (hL _ (Bf_mem h).2).le
          · exact (hT _ h).le
          · exact (hT _ (Bf_mem h).2).le
          · exact h.le
          · exact (hT _ h).le
        have hzM : z ≤ M := by
          rcases h2 with h | (⟨_, h⟩ | h) | ⟨_, h | h⟩
          · exact (hL _ (Bf_mem h).2).le
          · exact (hT _ h).le
          · exact (hT _ (Bf_mem h).2).le
          · exact h.le
          · exact (hT _ h).le
        have hxM : M ≠ x := by omega
        have hyM' : y ≠ M := by omega
        have mL : ∀ {p q}, Bf L p q → p ∈ L ∧ q ∈ L := fun h => Bf_mem h
        have mT : ∀ {p q}, Bf T p q → p ∈ T ∧ q ∈ T := fun h => Bf_mem h
        have hMT : M ∉ T := fun h => lt_irrefl _ (hT M h)
        have hML : M ∉ L := fun h => lt_irrefl _ (hL M h)
        rcases h2 with h2 | (⟨h, _⟩ | h2) | ⟨h2, h2'⟩
        · rcases h3 with h3 | (⟨h, h3⟩ | h3) | ⟨h3, h3' | h3'⟩
          · exact Or.inr (Or.inl ⟨z, h1, h2, h3⟩)
          · exact Or.inr (Or.inr ⟨pT.mem_iff.2 h3, pL.mem_iff.2 (mL h2).1⟩)
          · exact (hdis z (mL h2).2 (mT h3).1).elim
          · exact absurd h3' hyM'
          · exact Or.inr (Or.inr ⟨pT.mem_iff.2 h3', pL.mem_iff.2 (mL h2).1⟩)
        · exact absurd h hxM
        · rcases h3 with h3 | (⟨h, h3⟩ | h3) | ⟨h3, h3'⟩
          · exact (hdis z (mL h3).1 (mT h2).2).elim
          · exact absurd (h ▸ (mT h2).2) hMT
          · exact Or.inl ⟨z, h1, h2, h3⟩
          · exact (hdis z h3 (mT h2).2).elim
        · have hyT : y ∈ T := by
            rcases h3 with h3 | (⟨h, h3⟩ | h3) | ⟨h3, h3' | h3'⟩
            · rcases h2' with h | h
              · exact absurd (h ▸ (mL h3).1) hML
              · exact (hdis z (mL h3).1 h).elim
            · exact h3
            · exact (mT h3).2
            · exact absurd h3' hyM'
            · exact h3'
          exact Or.inr (Or.inr ⟨pT.mem_iff.2 hyT, pL.mem_iff.2 h2⟩)

def QQ (u : List ℕ) (k : ℕ) : Prop := ∀ v < k, (Bf u v k ↔ v % 2 = k % 2)

theorem iter_perm (n : ℕ) (w : List ℕ) (hw : w.Perm (List.range n)) (i : ℕ) :
    ((revstack n)^[i] w).Perm (List.range n) := by
  induction i with
  | zero => simpa using hw
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hnd : ((revstack n)^[i] w).Nodup := ih.nodup_iff.2 List.nodup_range
    exact (revstack_main n _ hnd (by rw [ih.length_eq]; simp)).1.trans ih

theorem iter_inv (n : ℕ) (w : List ℕ) (hw : w.Perm (List.range n)) (i : ℕ) :
    ∀ x y, x < y → y < n → n ≤ y + i → Bf ((revstack n)^[i] w) x y := by
  induction i with
  | zero => intro x y _ h1 h2; omega
  | succ i ih =>
    intro x y hxy hy hi
    have pi := iter_perm n w hw i
    have ps := iter_perm n w hw (i+1)
    have hnd : ((revstack n)^[i] w).Nodup := pi.nodup_iff.2 List.nodup_range
    rcases Bf_total (ps.mem_iff.2 (List.mem_range.2 (hxy.trans hy)))
      (ps.mem_iff.2 (List.mem_range.2 hy)) hxy.ne with h | h
    · exact h
    · exfalso
      rw [Function.iterate_succ_apply'] at h
      obtain ⟨z, h1, h2, h3⟩ := ((revstack_main n _ hnd (by rw [pi.length_eq]; simp)).2 x y hxy).1 h
      have hz : z < n := List.mem_range.1 (pi.mem_iff.1 (Bf_mem h2).2)
      exact Bf_asymm hnd h3 (ih y z h1 hz (by omega))

theorem iter_step (n : ℕ) (w : List ℕ) (hw : w.Perm (List.range n)) (i k : ℕ)
    (hk : 1 ≤ k) (hn : k + 2 + i = n) :
    QQ ((revstack n)^[i+1] w) k ↔ QQ ((revstack n)^[i] w) (k+1) := by
  have pi := iter_perm n w hw i
  have ps := iter_perm n w hw (i+1)
  have hnd : ((revstack n)^[i] w).Nodup := pi.nodup_iff.2 List.nodup_range
  have hnds : ((revstack n)^[i+1] w).Nodup := ps.nodup_iff.2 List.nodup_range
  have hinv := iter_inv n w hw i
  have hmain := (revstack_main n _ hnd (by rw [pi.length_eq]; simp)).2
  rw [← Function.iterate_succ_apply' (f := revstack n)] at hmain
  set u := (revstack n)^[i] w with hu
  set u' := (revstack n)^[i+1] w with hu'
  have hA : ∀ v < k, (Bf u' k v ↔ Bf u v (k+1) ∧ Bf u (k+1) k) := by
    intro v hv
    rw [hmain v k hv]
    constructor
    · rintro ⟨z, h1, h2, h3⟩
      have hz : z < n := List.mem_range.1 (pi.mem_iff.1 (Bf_mem h2).2)
      by_cases hzk : z = k+1
      · subst hzk; exact ⟨h2, h3⟩
      · exact absurd (hinv k z h1 hz (by omega)) (Bf_asymm hnd h3)
    · rintro ⟨h1, h2⟩
      exact ⟨k+1, by omega, h1, h2⟩
  have hB : ∀ v < k, (Bf u' v k ↔ ¬ (Bf u v (k+1) ∧ Bf u (k+1) k)) := by
    intro v hv
    rw [← hA v hv]
    constructor
    · exact fun h => Bf_asymm hnds h
    · intro h
      exact (Bf_total (ps.mem_iff.2 (List.mem_range.2 (by omega)))
        (ps.mem_iff.2 (List.mem_range.2 (by omega))) hv.ne).resolve_right h
  have hC : ¬ Bf u k (k+1) ↔ Bf u (k+1) k := by
    constructor
    · intro h
      exact (Bf_total (pi.mem_iff.2 (List.mem_range.2 (by omega)))
        (pi.mem_iff.2 (List.mem_range.2 (by omega))) (by omega)).resolve_left h
    · exact fun h => Bf_asymm hnd h
  constructor
  · intro h
    have h0 : Bf u (k+1) k := by
      by_contra hcon
      have h1 := (h (k-1) (by omega)).1 ((hB (k-1) (by omega)).2 (fun hh => hcon hh.2))
      omega
    intro v hv
    by_cases hvk : v = k
    · subst hvk
      constructor
      · intro h1; exact absurd h1 (hC.2 h0)
      · intro h1; omega
    · have hv' : v < k := by omega
      have h2 := h v hv'
      rw [hB v hv'] at h2
      constructor
      · intro h3
        have : ¬ (v % 2 = k % 2) := fun h4 => (h2.2 h4) ⟨h3, h0⟩
        omega
      · intro h3
        by_contra h4
        have := h2.1 (fun hh => h4 hh.1)
        omega
  · intro h
    have h0 : Bf u (k+1) k := by
      rw [← hC, h k (by omega)]; omega
    intro v hv
    rw [hB v hv, h v (by omega)]
    constructor
    · intro h1
      by_contra h2
      exact h1 ⟨by omega, h0⟩
    · rintro h1 ⟨h2, _⟩; omega

theorem iter_QQ (n : ℕ) (w : List ℕ) (hw : w.Perm (List.range n)) (i : ℕ) :
    ∀ k, 1 ≤ k → k + 1 + i = n → (QQ ((revstack n)^[i] w) k ↔ QQ w (n-1)) := by
  induction i with
  | zero => intro k _ h; have : k = n - 1 := by omega
            subst this; simp
  | succ i ih =>
    intro k hk h
    rw [iter_step n w hw i k hk (by omega)]
    exact ih (k+1) (by omega) (by omega)

theorem sorted_of_Bf (w : List ℕ) (hw : w.Nodup)
    (h : ∀ x ∈ w, ∀ y ∈ w, x < y → Bf w x y) : w.Pairwise (· < ·) := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [List.nodup_cons] at hw
    rw [List.pairwise_cons]
    constructor
    · intro y hy
      by_contra hcon
      have hne : y ≠ c := fun e => hw.1 (e ▸ hy)
      have := h y (by simp [hy]) c (by simp) (by omega)
      rcases this with ⟨h1, _⟩ | h1
      · exact hne h1.symm
      · exact hw.1 (Bf_mem h1).2
    · refine ih hw.2 (fun x hx y hy hxy => ?_)
      rcases h x (by simp [hx]) y (by simp [hy]) hxy with ⟨h1, _⟩ | h1
      · exact absurd (h1 ▸ hx) hw.1
      · exact h1

theorem range_Bf (n : ℕ) (hn : 2 ≤ n) : Bf (List.range n) 0 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  rw [List.range_succ_eq_map]
  left
  exact ⟨rfl, by simp⟩

theorem sorted_iff (n : ℕ) (hn : 3 ≤ n) (w : List ℕ) (hw : w.Perm (List.range n)) :
    (revstack n)^[n-2] w = List.range n ↔ ¬ QQ w (n-1) := by
  rw [← iter_QQ n w hw (n-2) 1 le_rfl (by omega)]
  have ps := iter_perm n w hw (n-2)
  have hnds : ((revstack n)^[n-2] w).Nodup := ps.nodup_iff.2 List.nodup_range
  constructor
  · intro h hQ
    have := (hQ 0 (by omega)).1 (by rw [h]; exact range_Bf n (by omega))
    omega
  · intro h
    have h01 : Bf ((revstack n)^[n-2] w) 0 1 := by
      by_contra hc
      apply h
      intro v hv
      have : v = 0 := by omega
      subst this
      exact ⟨fun h1 => absurd h1 hc, fun h1 => by omega⟩
    have hs := sorted_of_Bf _ hnds (by
      intro x hx y hy hxy
      have hy' : y < n := List.mem_range.1 (ps.mem_iff.1 hy)
      by_cases h2 : 2 ≤ y
      · exact iter_inv n w hw (n-2) x y hxy hy' (by omega)
      · have h3 : x = 0 := by omega
        have h4 : y = 1 := by omega
        subst h3; subst h4; exact h01)
    exact ps.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hs List.pairwise_lt_range

/-! enumeration -/

theorem des_cons2 (c y : ℕ) (w : List ℕ) :
    descents (c::y::w) = (if y < c then 1 else 0) + descents (y::w) := by
  simp only [descents, List.tail_cons, List.zip_cons_cons, List.countP_cons]
  by_cases h : y < c <;> simp [h, add_comm]

theorem des_one (c : ℕ) : descents [c] = 0 := by simp [descents]

theorem aux_pre (a : ℕ) (w : List ℕ) : ∀ c : ℕ, c < a → (∀ z ∈ w, z < a) →
    ((List.permutations'Aux a w).map (fun v => (X:ℝ[X])^(descents (c::v)))).sum =
      C ((descents (c::w) : ℝ)+1) * X^(descents (c::w)) +
      C ((w.length:ℝ) - descents (c::w)) * X^(descents (c::w)+1) := by
  induction w with
  | nil =>
    intro c hc _
    simp [des_cons2, des_one, not_lt.2 hc.le]
  | cons y ys ih =>
    intro c hc hw
    have hy : y < a := hw y (by simp)
    have IH := ih y hy (fun z hz => hw z (by simp [hz]))
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons]
    have e1 : (List.map ((fun v => (X:ℝ[X])^(descents (c::v))) ∘ List.cons y)
        (List.permutations'Aux a ys)).sum
        = X^(if y < c then 1 else 0) *
          ((List.permutations'Aux a ys).map (fun v => (X:ℝ[X])^(descents (y::v)))).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro v _
      simp only [Function.comp, des_cons2, pow_add]
    rw [e1, IH]
    simp only [des_cons2, not_lt.2 hc.le, if_neg, if_pos hy, List.length_cons, not_false_eq_true]
    generalize descents (y::ys) = d
    by_cases h : y < c
    · simp only [h, if_true]
      push_cast
      simp only [map_add, map_sub, map_one, map_zero]
      ring
    · simp only [h, if_false]
      push_cast
      simp only [map_add, map_sub, map_one, map_zero]
      ring

theorem aux_sum (a : ℕ) (w : List ℕ) (hw : ∀ z ∈ w, z < a) (hne : w ≠ []) :
    ((List.permutations'Aux a w).map (fun v => (X:ℝ[X])^(1+descents v))).sum =
      C ((descents w : ℝ)+1) * X^(descents w+1) +
      C ((w.length:ℝ) - descents w) * X^(descents w+2) := by
  cases w with
  | nil => exact absurd rfl hne
  | cons y ys =>
    have hy : y < a := hw y (by simp)
    have IH := aux_pre a ys y hy (fun z hz => hw z (by simp [hz]))
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons]
    have e1 : (List.map ((fun v => (X:ℝ[X])^(1+descents v)) ∘ List.cons y)
        (List.permutations'Aux a ys)).sum
        = X * ((List.permutations'Aux a ys).map (fun v => (X:ℝ[X])^(descents (y::v)))).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro v _
      simp only [Function.comp, pow_add, pow_one]
    rw [e1, IH]
    simp only [des_cons2, if_pos hy, List.length_cons]
    generalize descents (y::ys) = d
    push_cast
    simp only [map_add, map_sub, map_one, map_zero]
    ring

noncomputable def pp (l : List ℕ) : ℝ[X] :=
  ((List.permutations' l).map (fun w => (X:ℝ[X])^(1+descents w))).sum

theorem op_list (n : ℕ) (L : List (List ℕ)) :
    (L.map (fun w => C ((descents w : ℝ)+1) * X^(descents w+1) +
      C ((n:ℝ) - descents w) * X^(descents w+2))).sum =
    X*(1-X)*derivative ((L.map (fun w => (X:ℝ[X])^(1+descents w))).sum) +
      C ((n:ℝ)+1) * X * (L.map (fun w => (X:ℝ[X])^(1+descents w))).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons, derivative_add, ih]
    have : derivative ((X:ℝ[X])^(1+descents w)) = C ((descents w:ℝ)+1) * X^(descents w) := by
      rw [add_comm, derivative_X_pow]
      simp
    rw [this]
    simp only [map_add, map_sub, map_one, map_zero]
    ring

theorem ndp (s : List ℕ) (hs : s.Nodup) : (List.permutations' s).Nodup :=
  (List.permutations_perm_permutations' s).nodup_iff.1 (List.nodup_permutations s hs)

theorem sum_fm (g : List ℕ → List (List ℕ)) (f : List ℕ → ℝ[X]) (L : List (List ℕ)) :
    ((L.flatMap g).map f).sum = (L.map (fun w => ((g w).map f).sum)).sum := by
  induction L with
  | nil => simp
  | cons w L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

theorem pp_eq (l : List ℕ) (hl : l.Pairwise (· > ·)) (hne : l ≠ []) : pp l = E l.length := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    by_cases ht : t = []
    · subst ht
      simp [pp, des_one, E]
    · have IH := ih hl.2 ht
      have hlen : 0 < t.length := List.length_pos_iff.2 ht
      rw [List.length_cons, E, ← IH, pp, pp, ← op_list, List.permutations']
      rw [sum_fm]
      congr 1
      apply List.map_congr_left
      intro w hw
      have hp := List.mem_permutations'.1 hw
      have hwne : w ≠ [] := by
        intro e; subst e
        have := hp.length_eq
        simp at this; omega
      have := aux_sum a w (fun z hz => hl.1 z (hp.mem_iff.1 hz)) hwne
      rw [hp.length_eq] at this
      exact this

theorem des_append (M : ℕ) (v : List ℕ) (hv : ∀ z ∈ v, z < M) (hvne : v ≠ []) :
    ∀ u : List ℕ, u ≠ [] → (∀ z ∈ u, z < M) →
    descents (u ++ M :: v) = descents u + 1 + descents v := by
  have h0 : descents (M :: v) = 1 + descents v := by
    cases v with
    | nil => exact absurd rfl hvne
    | cons y ys => rw [des_cons2, if_pos (hv y (by simp))]
  intro u
  induction u with
  | nil => intro h; exact absurd rfl h
  | cons c u ih =>
    intro _ hu
    cases u with
    | nil =>
      have : ¬ M < c := not_lt.2 (hu c (by simp)).le
      simp only [List.cons_append, List.nil_append]
      rw [des_cons2, if_neg this, h0, des_one]; omega
    | cons y ys =>
      have := ih (by simp) (fun z hz => hu z (by simp [hz]))
      simp only [List.cons_append] at this ⊢
      rw [des_cons2, des_cons2, this]; omega

noncomputable def SS (n : ℕ) : Finset (List ℕ) := (List.permutations' (List.range n)).toFinset

theorem mem_SS (n : ℕ) (w : List ℕ) : w ∈ SS n ↔ w.Perm (List.range n) := by
  simp [SS]

theorem toF_sum (l : List ℕ) (hl : l.Nodup) :
    ∑ w ∈ (List.permutations' l).toFinset, (X:ℝ[X])^(1+descents w) = pp l := by
  rw [List.sum_toFinset _ (ndp l hl)]
  rfl

theorem perm_sum (n : ℕ) (g : List ℕ → ℝ[X]) :
    ∑ π : Equiv.Perm (Fin n), g (List.ofFn (fun i => (π i).val)) = ∑ w ∈ SS n, g w := by
  classical
  have hinj : Function.Injective
      (fun π : Equiv.Perm (Fin n) => List.ofFn (fun i => (π i).val)) := by
    intro π σ h
    have := List.ofFn_injective h
    ext i
    exact congrFun this i
  have himg : Finset.univ.image
      (fun π : Equiv.Perm (Fin n) => List.ofFn (fun i => (π i).val)) = SS n := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨π, _, rfl⟩ := Finset.mem_image.1 hw
      rw [mem_SS]
      have h1 := Equiv.Perm.ofFn_comp_perm π (fun i : Fin n => i.val)
      have h2 : List.ofFn (fun i : Fin n => i.val) = List.range n := by
        apply List.ext_getElem <;> simp
      rw [h2] at h1
      exact h1
    · rw [Finset.card_image_of_injective _ hinj, SS, List.toFinset_card_of_nodup
        (ndp _ List.nodup_range),
        (List.permutations_perm_permutations' _).symm.length_eq, List.length_permutations]
      simp [Fintype.card_perm]
  rw [← himg, Finset.sum_image (fun a _ b _ h => hinj h)]

def l1 (n : ℕ) : List ℕ := ((List.range (n-1)).filter (fun v => v % 2 = (n-1) % 2)).reverse

def l2 (n : ℕ) : List ℕ := ((List.range (n-1)).filter (fun v => ¬ v % 2 = (n-1) % 2)).reverse

theorem len_par (k : ℕ) : ((List.range k).filter (fun v => v % 2 = k % 2)).length = k/2 ∧
    ((List.range k).filter (fun v => ¬ v % 2 = k % 2)).length = (k+1)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : (List.range k).filter (fun v => v % 2 = (k+1) % 2) =
        (List.range k).filter (fun v => ¬ v % 2 = k % 2) := by
      apply List.filter_congr; intro v _; rw [decide_eq_decide]; omega
    have e2 : (List.range k).filter (fun v => ¬ v % 2 = (k+1) % 2) =
        (List.range k).filter (fun v => v % 2 = k % 2) := by
      apply List.filter_congr; intro v _; rw [decide_eq_decide]; omega
    have h1 : ¬ (k % 2 = (k+1) % 2) := by omega
    rw [List.range_succ, List.filter_append, List.filter_append, e1, e2, List.length_append,
      List.length_append, ih.1, ih.2]
    constructor
    · simp [h1]
    · simp [h1]; omega

theorem len1 (n : ℕ) (hn : 3 ≤ n) : (l1 n).length = (n-1)/2 := by
  rw [l1, List.length_reverse, (len_par (n-1)).1]

theorem len2 (n : ℕ) (hn : 3 ≤ n) : (l2 n).length = n/2 := by
  rw [l2, List.length_reverse, (len_par (n-1)).2]; congr 1; omega

theorem pw1 (n : ℕ) : (l1 n).Pairwise (· > ·) := by
  rw [l1, List.pairwise_reverse]; exact List.pairwise_lt_range.filter _

theorem pw2 (n : ℕ) : (l2 n).Pairwise (· > ·) := by
  rw [l2, List.pairwise_reverse]; exact List.pairwise_lt_range.filter _

theorem mem1 (n v : ℕ) : v ∈ l1 n ↔ v < n-1 ∧ v % 2 = (n-1) % 2 := by simp [l1]

theorem mem2 (n v : ℕ) : v ∈ l2 n ↔ v < n-1 ∧ ¬ v % 2 = (n-1) % 2 := by simp [l2]

theorem Bf_mid (M : ℕ) (u v : List ℕ) (x : ℕ) (hu : M ∉ u) (hv : M ∉ v) :
    Bf (u ++ M :: v) x M ↔ x ∈ u := by
  rw [Bf_append]
  constructor
  · rintro (h | (⟨_, h⟩ | h) | h)
    · exact absurd (Bf_mem h).2 hu
    · exact absurd h hv
    · exact absurd (Bf_mem h).2 hv
    · exact h.1
  · intro h; exact Or.inr (Or.inr ⟨h, by simp⟩)

theorem bad_sum (n : ℕ) (hn : 3 ≤ n) :
    ∑ w ∈ (SS n).filter (fun w => (revstack n)^[n-2] w ≠ List.range n), (X:ℝ[X])^(1+descents w)
      = E ((n-1)/2) * E (n/2) := by
  classical
  have n1 : l1 n ≠ [] := by
    intro h; have := len1 n hn; rw [h] at this; simp at this; omega
  have n2 : l2 n ≠ [] := by
    intro h; have := len2 n hn; rw [h] at this; simp at this; omega
  have nd1 : (l1 n).Nodup := (pw1 n).imp (fun h => ne_of_gt h)
  have nd2 : (l2 n).Nodup := (pw2 n).imp (fun h => ne_of_gt h)
  have h1 : E ((n-1)/2) = ∑ w ∈ (List.permutations' (l1 n)).toFinset, (X:ℝ[X])^(1+descents w) := by
    rw [toF_sum _ nd1, pp_eq _ (pw1 n) n1, len1 n hn]
  have h2 : E (n/2) = ∑ w ∈ (List.permutations' (l2 n)).toFinset, (X:ℝ[X])^(1+descents w) := by
    rw [toF_sum _ nd2, pp_eq _ (pw2 n) n2, len2 n hn]
  rw [h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  have lt1 : ∀ u : List ℕ, u.Perm (l1 n) → ∀ z ∈ u, z < n-1 := fun u hu z hz =>
    ((mem1 n z).1 (hu.mem_iff.1 hz)).1
  have lt2 : ∀ u : List ℕ, u.Perm (l2 n) → ∀ z ∈ u, z < n-1 := fun u hu z hz =>
    ((mem2 n z).1 (hu.mem_iff.1 hz)).1
  have hperm : ∀ u v : List ℕ, u.Perm (l1 n) → v.Perm (l2 n) →
      (u ++ (n-1) :: v).Perm (List.range n) := by
    intro u v hu hv
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 ?_
    · rw [List.nodup_append]
      refine ⟨hu.nodup_iff.2 nd1, List.nodup_cons.2
        ⟨fun h => lt_irrefl _ (lt2 v hv _ h), hv.nodup_iff.2 nd2⟩, ?_⟩
      intro z hz z' hz' e
      subst e
      rcases List.mem_cons.1 hz' with h | h
      · have := lt1 u hu z hz; omega
      · exact ((mem2 n z).1 (hv.mem_iff.1 h)).2 ((mem1 n z).1 (hu.mem_iff.1 hz)).2
    · intro z
      rw [List.mem_append, List.mem_cons, hu.mem_iff, hv.mem_iff, mem1, mem2, List.mem_range]
      omega
  refine Finset.sum_bij (fun p _ => p.1 ++ (n-1) :: p.2) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_product, List.mem_toFinset, List.mem_permutations'] at h
    obtain ⟨hu, hv⟩ := h
    have hp := hperm u v hu hv
    rw [Finset.mem_filter, mem_SS]
    refine ⟨hp, ?_⟩
    rw [Ne, sorted_iff n hn _ hp, not_not]
    intro x hx
    show Bf (u ++ (n-1) :: v) x (n-1) ↔ _
    rw [Bf_mid _ _ _ _ (fun h => lt_irrefl _ (lt1 u hu _ h)) (fun h => lt_irrefl _ (lt2 v hv _ h)),
      hu.mem_iff, mem1]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' e
    simp only [Finset.mem_product, List.mem_toFinset, List.mem_permutations'] at h h'
    simp only at e
    have t1 := takeW (n-1) v u (fun h0 => lt_irrefl _ (lt1 u h.1 _ h0))
    have t2 := takeW (n-1) v' u' (fun h0 => lt_irrefl _ (lt1 u' h'.1 _ h0))
    rw [← e] at t2
    have a1 : u = u' := t1.1.symm.trans t2.1
    have a2 := t1.2.symm.trans t2.2
    rw [List.cons.injEq] at a2
    rw [a1, a2.2]
  · intro w hw
    rw [Finset.mem_filter, mem_SS] at hw
    obtain ⟨hp, hb⟩ := hw
    rw [Ne, sorted_iff n hn _ hp, not_not] at hb
    have hm : (n-1) ∈ w := hp.mem_iff.2 (List.mem_range.2 (by omega))
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hm
    have hnd := hp.nodup_iff.2 List.nodup_range
    have hnd2 := List.nodup_append.1 hnd
    have hMu : (n-1) ∉ u := fun h => hnd2.2.2 _ h (n-1) (by simp) rfl
    have hMv : (n-1) ∉ v := (List.nodup_cons.1 hnd2.2.1).1
    have hlt : ∀ z, z ∈ u ∨ z ∈ v → z < n - 1 := by
      intro z hz
      have h3 : z < n := List.mem_range.1 (hp.mem_iff.1 (by
        rcases hz with h | h <;> simp [h]))
      have h4 : z ≠ n-1 := by
        rintro rfl; rcases hz with h | h
        · exact hMu h
        · exact hMv h
      omega
    have hu : u.Perm (l1 n) := by
      refine (List.perm_ext_iff_of_nodup hnd2.1 nd1).2 (fun z => ?_)
      rw [mem1]
      constructor
      · intro hz
        exact ⟨hlt z (Or.inl hz), (hb z (hlt z (Or.inl hz))).1 ((Bf_mid _ _ _ _ hMu hMv).2 hz)⟩
      · rintro ⟨h3, h4⟩
        exact (Bf_mid _ _ _ _ hMu hMv).1 ((hb z h3).2 h4)
    have hv : v.Perm (l2 n) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_cons.1 hnd2.2.1).2 nd2).2 (fun z => ?_)
      rw [mem2]
      constructor
      · intro hz
        refine ⟨hlt z (Or.inr hz), fun h4 => ?_⟩
        have := (Bf_mid _ _ _ _ hMu hMv).1 ((hb z (hlt z (Or.inr hz))).2 h4)
        exact hnd2.2.2 z this z (by simp [hz]) rfl
      · rintro ⟨h3, h4⟩
        have h5 : z ∈ u ++ (n-1) :: v := hp.mem_iff.2 (List.mem_range.2 (by omega))
        rw [List.mem_append, List.mem_cons] at h5
        rcases h5 with h5 | h5 | h5
        · exact absurd ((hb z h3).1 ((Bf_mid _ _ _ _ hMu hMv).2 h5)) h4
        · omega
        · exact h5
    refine ⟨(u, v), ?_, rfl⟩
    simp only [Finset.mem_product, List.mem_toFinset, List.mem_permutations']
    exact ⟨hu, hv⟩
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_product, List.mem_toFinset, List.mem_permutations'] at h
    have hune : u ≠ [] := fun e => n1 (List.Perm.nil_eq (e ▸ h.1)).symm
    have hvne : v ≠ [] := fun e => n2 (List.Perm.nil_eq (e ▸ h.2)).symm
    simp only
    rw [des_append (n-1) v (lt2 v h.2) hvne u hune (lt1 u h.1)]
    ring

theorem revPoly_eq (n : ℕ) (hn : 3 ≤ n) : revPoly n = W n := by
  classical
  have h0 : revPoly n = ∑ w ∈ SS n,
      (if (revstack n)^[n-2] w = List.range n then (X:ℝ[X])^(1+descents w) else 0) := by
    rw [← perm_sum]
    unfold revPoly
    apply Finset.sum_congr rfl
    intro π _
    simp only
  have h1 : ∑ w ∈ SS n, (X:ℝ[X])^(1+descents w) = E n := by
    have hr : (List.range n).Perm (List.range n).reverse := (List.reverse_perm _).symm
    have : SS n = (List.permutations' (List.range n).reverse).toFinset := by
      ext w; rw [mem_SS, List.mem_toFinset, List.mem_permutations']
      exact ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
    rw [this, toF_sum _ (List.nodup_reverse.2 List.nodup_range), pp_eq]
    · simp
    · rw [List.pairwise_reverse]; exact List.pairwise_lt_range
    · intro h
      have := congrArg List.length h
      simp at this; omega
  rw [h0, W, ← h1, ← bad_sum n hn, ← Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not (SS n) (fun w => (revstack n)^[n-2] w = List.range n)
      (fun w => (X:ℝ[X])^(1+descents w))]
  simp

/-! polynomial skeleton -/

theorem E_coeff (n k : ℕ) : (E (n+1)).coeff (k+1) =
    ((k:ℝ)+1)*(E n).coeff (k+1) + ((n:ℝ)+1-k)*(E n).coeff k := by
  have h : E (n+1) = X * derivative (E n) - X * (X * derivative (E n))
      + C ((n:ℝ)+1) * (X * E n) := by rw [E]; ring
  rw [h, coeff_add, coeff_sub, coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_X_mul, coeff_derivative]
  cases k with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem E_coeff0 (n : ℕ) : (E (n+1)).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, E]; simp

theorem E_high (n : ℕ) : ∀ k, n < k → (E n).coeff k = 0 := by
  induction n with
  | zero => intro k hk; simp [E, coeff_one, hk.ne']
  | succ n ih =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    rw [E_coeff, ih (j+1) (by omega), ih j (by omega)]; simp

theorem E_top (n : ℕ) : (E n).coeff n = 1 := by
  induction n with
  | zero => simp [E]
  | succ n ih => rw [E_coeff, E_high n (n+1) (by omega), ih]; ring

theorem E_one (n : ℕ) : (E (n+1)).coeff 1 = 1 := by
  induction n with
  | zero => have := E_top 1; simpa using this
  | succ n ih => rw [E_coeff, E_coeff0]; simp [ih]

theorem E_natDegree_le (n : ℕ) : (E n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 (fun k hk => E_high n k hk)

noncomputable def V (n : ℕ) : ℝ[X] := divX (W n)

theorem W_coeff (n : ℕ) (hn : 3 ≤ n) : (W n).coeff 0 = 0 ∧ (W n).coeff 1 = 1 ∧
    (W n).coeff n = 1 ∧ ∀ k, n < k → (W n).coeff k = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, (n-1)/2 = a+1 := ⟨(n-1)/2-1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, n/2 = b+1 := ⟨n/2-1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  have hdeg : (E (a+1) * E (b+1)).natDegree ≤ j :=
    natDegree_mul_le.trans (by
      have := E_natDegree_le (a+1); have := E_natDegree_le (b+1); omega)
  have hhi : ∀ k, j < k → (E (a+1) * E (b+1)).coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  unfold W
  rw [ha, hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_sub, mul_coeff_zero, E_coeff0, E_coeff0]; simp
  · rw [coeff_sub, mul_coeff_one, E_coeff0, E_coeff0, E_one]; simp
  · rw [coeff_sub, hhi _ (by omega), E_top]; simp
  · intro k hk
    rw [coeff_sub, hhi _ (by omega), E_high _ _ hk]; simp

theorem W_V (n : ℕ) (hn : 3 ≤ n) : W n = X * V n := by
  have := divX_mul_X_add (W n)
  rw [(W_coeff n hn).1, C_0, add_zero] at this
  rw [V, mul_comm]; exact this.symm

theorem V_monic (m : ℕ) (hm : 2 ≤ m) : (V (m+1)).Monic ∧ (V (m+1)).natDegree = m ∧
    (V (m+1)).eval 0 = 1 := by
  obtain ⟨_, h1, h2, h3⟩ := W_coeff (m+1) (by omega)
  have hle : (V (m+1)).natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.2 (fun k hk => by
    rw [V, coeff_divX]; exact h3 _ (by omega))
  have hc : (V (m+1)).coeff m = 1 := by rw [V, coeff_divX]; exact h2
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one m hle hc, ?_, ?_⟩
  · exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  · rw [← coeff_zero_eq_eval_zero, V, coeff_divX]; exact h1

theorem prod_of_roots (m : ℕ) (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = m)
    (r : Fin m → ℝ) (hr : StrictMono r) (h : ∀ i, p.eval (r i) = 0) :
    p = ∏ i, (X - C (r i)) := by
  have hdvd : (∏ i, (X - C (r i))) ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact pairwise_coprime_X_sub_C hr.injective hij
    · intro i _; exact dvd_iff_isRoot.2 (h i)
  have hm : (∏ i, (X - C (r i))).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hd2 : (∏ i, (X - C (r i))).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp
  exact (eq_of_monic_of_dvd_of_natDegree_le hm hp hdvd (by rw [hd, hd2])).symm ▸ rfl

theorem ivt_root (p : ℝ[X]) (a b : ℝ) (hab : a < b) (h : p.eval a * p.eval b < 0) :
    ∃ c, a < c ∧ c < b ∧ p.eval c = 0 := by
  have hc : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo' hab.le hc ⟨h2, h1⟩
    exact ⟨c, hc1.1, hc1.2, hc2⟩
  · obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo hab.le hc ⟨h1, h2⟩
    exact ⟨c, hc1.1, hc1.2, hc2⟩

theorem far_sign (p : ℝ[X]) (hp : p.Monic) (m : ℕ) (hd : p.natDegree = m+1) (B : ℝ) :
    ∃ q, q < B ∧ 0 < (-1:ℝ)^(m+1) * p.eval q := by
  set P : ℝ[X] := C ((-1:ℝ)^(m+1)) * p.comp (-X) with hP
  have hcd : (p.comp (-X)).natDegree = m+1 := by rw [natDegree_comp, hd]; simp
  have hcl : (p.comp (-X)).leadingCoeff = (-1:ℝ)^(m+1) := by
    rw [leadingCoeff_comp (by simp), hp.leadingCoeff, hd]; simp
  have hsq : ((-1:ℝ)^(m+1)) * (-1:ℝ)^(m+1) = 1 := by rw [← mul_pow]; simp
  have hPl : P.leadingCoeff = 1 := by rw [hP, leadingCoeff_mul, leadingCoeff_C, hcl, hsq]
  have hPd : 0 < P.degree := by
    rw [← natDegree_pos_iff_degree_pos, hP, natDegree_C_mul (pow_ne_zero _ (by norm_num)), hcd]
    omega
  have ht := P.tendsto_atTop_of_leadingCoeff_nonneg hPd (by rw [hPl]; exact zero_le_one)
  obtain ⟨x, hx1, hx2⟩ := ((ht.eventually_gt_atTop 0).and
    (Filter.eventually_gt_atTop (-B))).exists
  refine ⟨-x, by linarith, ?_⟩
  simpa [hP, eval_comp] using hx1

/-- alternating signs at `m+2` points give `m+1` roots between them -/
theorem alt_roots (p : ℝ[X]) (m : ℕ) (Q : Fin (m+2) → ℝ) (hQ : StrictMono Q)
    (h : ∀ i : Fin (m+2), 0 < (-1:ℝ)^(m+1-(i:ℕ)) * p.eval (Q i)) :
    ∃ s : Fin (m+1) → ℝ, ∀ i, Q i.castSucc < s i ∧ s i < Q i.succ ∧ p.eval (s i) = 0 := by
  have : ∀ i : Fin (m+1), ∃ c, Q i.castSucc < c ∧ c < Q i.succ ∧ p.eval c = 0 := by
    intro i
    apply ivt_root p _ _ (hQ Fin.castSucc_lt_succ)
    have h1 := h i.castSucc
    have h2 := h i.succ
    have e : m+1-((i.castSucc : Fin (m+2)):ℕ) = (m+1-((i.succ : Fin (m+2)):ℕ))+1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; have := i.2; omega
    rw [e, pow_succ] at h1
    generalize m+1-((i.succ : Fin (m+2)):ℕ) = d at h1 h2
    rcases neg_one_pow_eq_or ℝ d with h3 | h3 <;> rw [h3] at h1 h2 <;> nlinarith
  choose s hs using this
  exact ⟨s, hs⟩

def Goal (m : ℕ) : Prop := ∃ r : Fin m → ℝ, ∃ s : Fin (m+1) → ℝ,
      StrictMono r ∧ StrictMono s ∧ (∀ i, r i < 0) ∧ (∀ j, s j < 0) ∧
      W (m+1) = X*(∏ i, (X-C (r i))) ∧
      W (m+2) = X*(∏ j, (X-C (s j))) ∧
      ∀ i : Fin m, s i.castSucc < r i ∧ r i < s i.succ

theorem W_rec (n : ℕ) (hn : 1 ≤ n) :
    X*(1-X)*derivative (W n) + C ((n:ℝ)+1) * X * W n =
      E (n+1) - E ((n-1)/2+1) * E (n/2) - E ((n-1)/2) * E (n/2+1) ∧
    W (n+1) = E (n+1) - E ((n-1)/2+1) * E (n/2) := by
  constructor
  · have hc : (n:ℝ) = ((n-1)/2 : ℕ) + ((n/2 : ℕ):ℝ) + 1 := by
      have : n = (n-1)/2 + n/2 + 1 := by omega
      exact_mod_cast this
    unfold W
    rw [E, E, E]
    generalize (n-1)/2 = a at *
    generalize n/2 = b at *
    rw [derivative_sub, derivative_mul]
    have : C ((n:ℝ)+1) = C ((a:ℝ)+1) + C ((b:ℝ)+1) := by
      rw [← C_add]; refine congrArg C ?_; rw [hc]; ring
    rw [this]; ring
  · unfold W
    have e1 : (n+1-1)/2 = n/2 := by omega
    have e2 : (n+1)/2 = (n-1)/2+1 := by omega
    rw [e1, e2]; ring

theorem prod_sign (m : ℕ) (r : Fin m → ℝ) (hr : StrictMono r) (i : Fin m) :
    0 < (-1:ℝ)^(m-1-(i:ℕ)) * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  have h1 : (-1:ℝ)^(m-1-(i:ℕ)) = ∏ j ∈ Finset.univ.erase i, (if i < j then (-1:ℝ) else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have : (Finset.univ.erase i).filter (fun j => i < j) = Finset.Ioi i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, Finset.mem_Ioi]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨⟨h.ne', trivial⟩, h⟩
    rw [this, Fin.card_Ioi]
  rw [h1, ← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j hj
  have hne := (Finset.mem_erase.1 hj).1
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (not_lt.2 h.le)]; have := hr h; linarith
  · rw [if_pos h]; have := hr h; linarith

theorem step_of_roots (m : ℕ) (hm : 2 ≤ m) (hK : KEY (m+1)) (r : Fin m → ℝ) (hr : StrictMono r)
    (hneg : ∀ i, r i < 0) (hW : W (m+1) = X*(∏ i, (X-C (r i)))) : Goal m := by
  classical
  obtain ⟨hmo, hdeg, h0⟩ := V_monic (m+1) (by omega)
  have hsign : ∀ i : Fin m, 0 < (-1:ℝ)^(m-(i:ℕ)) * (V (m+2)).eval (r i) := by
    intro i
    have hz : (W (m+1)).eval (r i) = 0 := by
      rw [hW, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
    have hk := hK (r i) (hneg i) hz
    obtain ⟨e1, e2⟩ := W_rec (m+1) (by omega)
    rw [← e1] at hk
    have e3 : (W (m+1+1)).eval (r i) = (X*(1-X)*derivative (W (m+1)) + C (((m+1:ℕ):ℝ)+1) * X * W (m+1)).eval (r i)
        + (E ((m+1-1)/2) * E ((m+1)/2+1)).eval (r i) := by
      rw [e1, e2, ← eval_add]; refine congrArg (eval (r i)) ?_; ring
    have hder : (derivative (W (m+1))).eval (r i) = r i * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
      rw [hW, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp [derivative_mul, eval_prod]
    set P := (E ((m+1-1)/2) * E ((m+1)/2+1)).eval (r i) with hP
    have hG : (X*(1-X)*derivative (W (m+1)) + C (((m+1:ℕ):ℝ)+1) * X * W (m+1)).eval (r i)
        = r i * (1 - r i) * (r i * ∏ j ∈ Finset.univ.erase i, (r i - r j)) := by
      rw [eval_add]; simp only [eval_mul, hz, hder]; simp
    rw [hG] at hk e3
    have hWV := W_V (m+1+1) (by omega)
    rw [hWV, eval_mul, eval_X] at e3
    have hs := prod_sign m r hr i
    have e4 : m-(i:ℕ) = (m-1-(i:ℕ))+1 := by have := i.2; omega
    rw [e4, pow_succ]
    set R := ∏ j ∈ Finset.univ.erase i, (r i - r j) with hR
    generalize m-1-(i:ℕ) = d at hs
    have hri := hneg i
    show 0 < (-1:ℝ)^d * -1 * (V (m+1+1)).eval (r i)
    have hcoef : 0 < r i * (1 - r i) * r i := by
      have : r i * (1 - r i) * r i = (r i)^2 * (1 - r i) := by ring
      rw [this]; have := sq_pos_of_neg hri; have : 0 < 1 - r i := by linarith
      positivity
    have e5 : r i * (1 - r i) * (r i * R) = (r i * (1 - r i) * r i) * R := by ring
    rw [e5] at hk e3
    rcases neg_one_pow_eq_or ℝ d with h3 | h3 <;> rw [h3] at hs ⊢
    · have hR0 : 0 < R := by linarith
      have h5 := mul_pos hcoef hR0
      rw [abs_of_pos h5] at hk
      have h6 := neg_abs_le P
      have h7 : 0 < r i * (V (m+1+1)).eval (r i) := by rw [e3]; linarith
      nlinarith [neg_of_mul_pos_right h7 hri.le]
    · have hR0 : R < 0 := by linarith
      have h5 := mul_neg_of_pos_of_neg hcoef hR0
      rw [abs_of_neg h5] at hk
      have h6 := le_abs_self P
      have h7 : r i * (V (m+1+1)).eval (r i) < 0 := by rw [e3]; linarith
      nlinarith [pos_of_mul_neg_right h7 hri.le]
  obtain ⟨q, hq1, hq2⟩ := far_sign (V (m+2)) hmo m hdeg (r ⟨0, by omega⟩)
  let Q : Fin (m+2) → ℝ := Fin.cons q (Fin.snoc (α := fun _ => ℝ) r 0)
  have Q0 : Q 0 = q := rfl
  have Qs : ∀ i : Fin (m+1), Q i.succ = (Fin.snoc (α := fun _ => ℝ) r 0 : Fin (m+1) → ℝ) i := fun i => rfl
  have Qr : ∀ i : Fin m, Q i.castSucc.succ = r i := fun i => by rw [Qs, Fin.snoc_castSucc]
  have Ql : Q (Fin.last m).succ = 0 := by rw [Qs, Fin.snoc_last]
  have hQ : StrictMono Q := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have : (0 : Fin (m+1)) = (⟨0, by omega⟩ : Fin m).castSucc := rfl
      rw [this, Qr]
      exact hq1
    · have e : (j.succ : Fin (m+1)).castSucc = j.castSucc.succ := rfl
      rw [e, Qr]
      by_cases hj : (j:ℕ)+1 < m
      · have : (j.succ : Fin (m+1)) = (⟨(j:ℕ)+1, hj⟩ : Fin m).castSucc := rfl
        rw [this, Qr]
        exact hr (by rw [Fin.lt_def]; simp)
      · have : (j.succ : Fin (m+1)) = Fin.last m := by
          ext; simp; have := j.2; omega
        rw [this, Ql]; exact hneg j
  obtain ⟨s, hs⟩ := alt_roots (V (m+2)) m Q hQ (by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Q0]; simpa using hq2
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Ql, h0]; simp
      · rw [Qr]
        have := hsign k
        simpa using this)
  have hsm : StrictMono s := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have h1 := (hs i.castSucc).2.1
    have h2 := (hs i.succ).1
    have e : (i.succ : Fin (m+1)).castSucc = i.castSucc.succ := rfl
    rw [e] at h2
    exact h1.trans h2
  refine ⟨r, s, hr, hsm, hneg, ?_, hW, ?_, ?_⟩
  · intro j
    have h1 := (hs j).2.1
    have h2 : Q j.succ ≤ Q (Fin.last m).succ := hQ.monotone (Fin.succ_le_succ_iff.2 (Fin.le_last j))
    rw [Ql] at h2; linarith
  · rw [W_V (m+2) (by omega)]
    refine congrArg (fun p : ℝ[X] => X * p) ?_
    exact prod_of_roots (m+1) _ hmo hdeg s hsm (fun i => (hs i).2.2)
  · intro i
    have h1 := (hs i.castSucc).2.1
    have h2 := (hs i.succ).1
    have e : (i.succ : Fin (m+1)).castSucc = i.castSucc.succ := rfl
    rw [e] at h2
    rw [Qr] at h1 h2
    exact ⟨h1, h2⟩

theorem all_goal (N : ℕ) (hN : 2 ≤ N) (hb : ∀ m, 2 ≤ m → m ≤ N → Goal m)
    (hK : ∀ n, N + 1 ≤ n → KEY n) : ∀ m, 2 ≤ m → Goal m := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro hm
    by_cases h : m + 1 ≤ N
    · exact hb _ hm h
    · obtain ⟨r, s, _, hs, _, hsn, _, hW, _⟩ := ih (by omega)
      exact step_of_roots (m+1) hm (hK _ (by omega)) s hs hsn hW

/-! base cases by exact arithmetic -/

def frc {α : Type} (x : ℤ) (f : ℤ → α) : α :=
  match x with
  | .ofNat 0 => f (.ofNat 0)
  | .ofNat (n+1) => f (.ofNat (n+1))
  | .negSucc 0 => f (.negSucc 0)
  | .negSucc (n+1) => f (.negSucc (n+1))

theorem frc_eq {α : Type} (x : ℤ) (f : ℤ → α) : frc x f = f x := by
  rcases x with (_ | n) | (_ | n) <;> rfl

def frcL {α : Type} : List ℤ → (List ℤ → α) → α
  | [], f => f []
  | c::cs, f => frc c fun c' => frcL cs fun cs' => f (c'::cs')

theorem frcL_eq {α : Type} (l : List ℤ) : ∀ f : List ℤ → α, frcL l f = f l := by
  induction l with
  | nil => intro f; rfl
  | cons c cs ih => intro f; rw [frcL, frc_eq, ih]

def stepL (n : ℤ) : ℤ → ℤ → List ℤ → List ℤ
  | k, p, [] => [(n+2-k)*p]
  | k, p, c::cs => (k*c+(n+2-k)*p) :: stepL n (k+1) c cs

def frcN {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | n+1 => f (n+1)

theorem frcN_eq {α : Type} (x : ℕ) (f : ℕ → α) : frcN x f = f x := by
  cases x <;> rfl

def pk (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::l => c + B * pk B l

def sm : List ℤ → ℤ
  | [] => 0
  | c::l => (c.natAbs:ℤ) + sm l

def zz (u d : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::l => c*d^(l.length+1) - u*zz u d l

def md (B : ℕ) (p : ℕ × ℕ) : ℕ := Nat.add (Nat.mul p.2 B) p.1

def rr (P L B : ℕ) (p : ℕ × ℕ) : ℕ := Nat.mod (Nat.mul (Nat.pow p.2 L) P) (md B p)

def psg (P L B : ℕ) (p : ℕ × ℕ) : Bool :=
  Nat.blt 0 (rr P L B p) && Nat.blt (Nat.mul 2 (rr P L B p)) (md B p)

def nsg (P L B : ℕ) (p : ℕ × ℕ) : Bool := Nat.blt (md B p) (Nat.mul 2 (rr P L B p))

def ng (P L B X : ℕ) (p q : ℕ × ℕ) : Bool :=
  Nat.ble p.1 X && Nat.ble p.2 X && Nat.ble q.1 X && Nat.ble q.2 X &&
  ((psg P L B p && nsg P L B q) || (nsg P L B p && psg P L B q))

def nf (n : ℕ) (e a b : List ℤ) (k : (ℕ × ℕ → ℕ × ℕ → Bool) → Bool) : Bool :=
  frcN n fun n => frcN (Nat.pow 2 (n+1)) fun X => frcN (Nat.pow 2 ((n+1)*(n+1)+320)) fun B =>
  frc (pk (B:ℤ) e - pk (B:ℤ) a * pk (B:ℤ) b) fun P =>
  decide (2*((sm e + sm a * sm b) * ((Nat.pow X (n+1) : ℕ):ℤ)) < (B:ℤ)) && decide (0 ≤ P) &&
  k (ng P.toNat (n+1) B X)

def ltp (p q : ℕ × ℕ) : Bool :=
  Nat.blt 0 p.2 && Nat.blt 0 q.2 && Nat.blt 0 q.1 && Nat.blt (q.1*p.2) (p.1*q.2)

def chk (f f' : ℕ × ℕ → ℕ × ℕ → Bool) : ℕ → List (ℕ × ℕ) → Bool
  | 0, [p, q] => ltp p q && f' p q
  | m+1, p::q::r::rest => ltp p q && f' p q && ltp q r && f q r && chk f f' m (r::rest)
  | _, _ => false

def loop : List (List (ℕ × ℕ)) → ℕ → List (List ℤ) → (ℕ × ℕ → ℕ × ℕ → Bool) → Bool
  | [], _, _, _ => true
  | c::cs, n, T, f =>
    frcL (stepL n 0 0 (T.getD 0 [])) fun e =>
    nf (n+1) e ((e::T).getD (n+1-n/2) []) ((e::T).getD (n+1-(n+1)/2) []) fun f' =>
    chk f f' (n-1) c && loop cs (n+1) (e::T) f'

noncomputable def toP : List ℤ → ℝ[X]
  | [] => 0
  | c::cs => C (c:ℝ) + X * toP cs

theorem toP_step (n : ℤ) (l : List ℤ) : ∀ k p : ℤ, toP (stepL n k p l) =
    C (((n:ℝ)+2-k)*p) + C (k:ℝ) * toP l + X * derivative (toP l) +
      C ((n:ℝ)+1-k) * X * toP l - X^2 * derivative (toP l) := by
  induction l with
  | nil => intro k p; simp [stepL, toP]
  | cons c cs ih =>
    intro k p
    rw [stepL, toP, ih, toP]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, Int.cast_add,
      Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_ofNat, map_add, map_sub, map_mul,
      map_one]
    have h2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
    rw [h2]
    ring

theorem stepL_len (n : ℤ) (l : List ℤ) : ∀ k p : ℤ, (stepL n k p l).length = l.length + 1 := by
  induction l with
  | nil => intro k p; rfl
  | cons c cs ih => intro k p; rw [stepL, List.length_cons, ih, List.length_cons]

theorem sm_nonneg (l : List ℤ) : 0 ≤ sm l := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih => rw [sm]; positivity

theorem zz_eval (u d : ℤ) (hd : 0 < d) (l : List ℤ) :
    ((zz u d l : ℤ):ℝ) = (d:ℝ)^l.length * (toP l).eval (-(u:ℝ)/d) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  induction l with
  | nil => simp [zz, toP]
  | cons c l ih =>
    simp only [zz, toP, eval_add, eval_C, eval_mul, eval_X, List.length_cons]
    push_cast
    rw [ih, pow_succ]
    field_simp
    ring

theorem zz_bd (u d X : ℤ) (hu : 0 ≤ u) (huX : u ≤ X) (hd : 0 < d) (hdX : d ≤ X) (l : List ℤ) :
    |zz u d l| ≤ sm l * X^l.length := by
  have hX : 0 ≤ X := hu.trans huX
  induction l with
  | nil => simp [zz, sm]
  | cons c l ih =>
    have h0 := sm_nonneg l
    have h1 : |c*d^(l.length+1)| ≤ |c| * X^(l.length+1) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ d^(l.length+1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdX _) (abs_nonneg _)
    have h2 : |u*zz u d l| ≤ X * (sm l * X^l.length) := by
      rw [abs_mul, abs_of_nonneg hu]
      exact mul_le_mul huX ih (abs_nonneg _) hX
    have h3 : |zz u d (c::l)| ≤ |c*d^(l.length+1)| + |u*zz u d l| := by
      rw [zz, abs_le]
      constructor
      · linarith [neg_abs_le (c*d^(l.length+1)), le_abs_self (u*zz u d l)]
      · linarith [le_abs_self (c*d^(l.length+1)), neg_abs_le (u*zz u d l)]
    rw [sm, List.length_cons, Int.natCast_natAbs]
    have h4 : (|c| + sm l) * X^(l.length+1) = |c| * X^(l.length+1) + X * (sm l * X^l.length) := by
      ring
    rw [h4]; linarith

theorem zz_mod (u d B : ℤ) (l : List ℤ) : (d*B+u) ∣ d^l.length * pk B l - zz u d l := by
  induction l with
  | nil => simp [zz, pk]
  | cons c l ih =>
    have h : d^(c::l).length * pk B (c::l) - zz u d (c::l) =
        (d*B+u)*(d^l.length * pk B l) - u*(d^l.length * pk B l - zz u d l) := by
      rw [zz, pk, List.length_cons]; ring
    rw [h]
    exact dvd_sub (dvd_mul_right _ _) (ih.mul_left u)

theorem res_sign (Z r M : ℤ) (h1 : M ∣ r - Z) (h2 : 2*|Z| < M) (h3 : 0 ≤ r) (h4 : r < M) :
    (0 < r → 2*r < M → 0 < Z) ∧ (M < 2*r → Z < 0) := by
  have h5 := neg_abs_le Z
  have h6 := le_abs_self Z
  constructor
  · intro a1 a2
    have h7 : r - Z = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> linarith)
    linarith
  · intro a1
    have h7 : r - Z - M = 0 := Int.eq_zero_of_abs_lt_dvd (dvd_sub h1 dvd_rfl)
      (by rw [abs_lt]; constructor <;> linarith)
    linarith

noncomputable def vl (p : ℕ × ℕ) : ℝ := -(p.1:ℝ)/p.2

def NS (f : ℕ × ℕ → ℕ × ℕ → Bool) (g : ℝ[X]) : Prop := ∀ p q : ℕ × ℕ, 0 < p.2 → 0 < q.2 →
  f p q = true → g.eval (vl p) * g.eval (vl q) < 0

theorem sgn_spec (n : ℕ) (e a b : List ℤ) (P B X : ℕ) (he : e.length = n+1)
    (hab : a.length + b.length = n+1) (hP : (P:ℤ) = pk (B:ℤ) e - pk (B:ℤ) a * pk (B:ℤ) b)
    (hB : 2*((sm e + sm a * sm b) * (X:ℤ)^(n+1)) < (B:ℤ)) (p : ℕ × ℕ) (hp : 0 < p.2)
    (h1 : p.1 ≤ X) (h2 : p.2 ≤ X) :
    (psg P (n+1) B p = true → 0 < (toP e - toP a * toP b).eval (vl p)) ∧
    (nsg P (n+1) B p = true → (toP e - toP a * toP b).eval (vl p) < 0) := by
  obtain ⟨u, d⟩ := p
  simp only at hp h1 h2
  have hd : (0:ℤ) < d := by exact_mod_cast hp
  have hu : (0:ℤ) ≤ u := Int.natCast_nonneg u
  have h1' : (u:ℤ) ≤ X := by exact_mod_cast h1
  have h2' : (d:ℤ) ≤ X := by exact_mod_cast h2
  have hB0 : (0:ℤ) ≤ B := Int.natCast_nonneg B
  have be := zz_bd u d X hu h1' hd h2' e
  have ba := zz_bd u d X hu h1' hd h2' a
  have bb := zz_bd u d X hu h1' hd h2' b
  have me := zz_mod u d B e
  have ma := zz_mod u d B a
  have mb := zz_mod u d B b
  have hval : (((zz u d e - zz u d a * zz u d b : ℤ)):ℝ) =
      (d:ℝ)^(n+1) * (toP e - toP a * toP b).eval (vl (u, d)) := by
    push_cast
    rw [zz_eval _ _ hd, zz_eval _ _ hd, zz_eval _ _ hd, he, eval_sub, eval_mul, ← hab, pow_add, vl]
    simp only [Int.cast_natCast]
    ring
  have hZ : |zz u d e - zz u d a * zz u d b| ≤ (sm e + sm a * sm b) * (X:ℤ)^(n+1) := by
    have k1 := mul_le_mul ba bb (abs_nonneg _) ((abs_nonneg _).trans ba)
    rw [← abs_mul] at k1
    have k2 : sm a * (X:ℤ)^a.length * (sm b * (X:ℤ)^b.length) = sm a * sm b * (X:ℤ)^(n+1) := by
      rw [← hab, pow_add]; ring
    rw [k2] at k1
    rw [he] at be
    have k3 := abs_sub_abs_le_abs_sub (zz u d e) (zz u d a * zz u d b)
    rw [add_mul, abs_le]
    rw [abs_le] at be k1
    constructor <;> linarith [be.1, be.2, k1.1, k1.2]
  have hM : (0:ℤ) < d*B+u := by
    have k0 : (0:ℤ) ≤ (sm e + sm a * sm b) * (X:ℤ)^(n+1) := (abs_nonneg _).trans hZ
    have : (0:ℤ) < B := by linarith
    positivity
  have hBM : (B:ℤ) ≤ d*B+u := by
    have k5 : 1*(B:ℤ) ≤ d*B := mul_le_mul_of_nonneg_right (by linarith) hB0
    linarith
  have hdv : ((d:ℤ)*B+u) ∣ (d:ℤ)^(n+1) * P - (zz u d e - zz u d a * zz u d b) := by
    have k1 : (d:ℤ)^(n+1) * P - (zz u d e - zz u d a * zz u d b) =
        ((d:ℤ)^e.length * pk B e - zz u d e) -
        ((d:ℤ)^a.length * pk B a * ((d:ℤ)^b.length * pk B b - zz u d b) +
          ((d:ℤ)^a.length * pk B a - zz u d a) * zz u d b) := by
      rw [hP, he]
      have : (d:ℤ)^(n+1) = (d:ℤ)^a.length * (d:ℤ)^b.length := by rw [← hab, pow_add]
      rw [this]; ring
    rw [k1]
    exact dvd_sub me (dvd_add (mb.mul_left _) (ma.mul_right _))
  have hrr : ((rr P (n+1) B (u,d) : ℕ):ℤ) = ((d:ℤ)^(n+1) * P) % (d*B+u) := by
    show (((d^(n+1)*P) % (d*B+u) : ℕ):ℤ) = _
    push_cast; rfl
  have hmd : ((md B (u,d) : ℕ):ℤ) = d*B+u := by
    show ((d*B+u : ℕ):ℤ) = _
    push_cast; rfl
  have hr0 := Int.emod_nonneg ((d:ℤ)^(n+1) * P) hM.ne'
  have hr1 := Int.emod_lt_of_pos ((d:ℤ)^(n+1) * P) hM
  have hdv2 : ((d:ℤ)*B+u) ∣ ((d:ℤ)^(n+1) * P) % (d*B+u) - (zz u d e - zz u d a * zz u d b) := by
    have k1 : ((d:ℤ)^(n+1) * P) % (d*B+u) - (zz u d e - zz u d a * zz u d b) =
      ((d:ℤ)^(n+1) * P - (zz u d e - zz u d a * zz u d b)) -
        (d*B+u) * (((d:ℤ)^(n+1) * P) / (d*B+u)) := by
      have := Int.emod_add_mul_ediv ((d:ℤ)^(n+1) * P) (d*B+u)
      linarith
    rw [k1]; exact dvd_sub hdv (dvd_mul_right _ _)
  obtain ⟨s1, s2⟩ := res_sign _ _ _ hdv2 (by linarith) hr0 hr1
  rw [← hrr, ← hmd] at s1 s2
  have hdp : (0:ℝ) < (d:ℝ)^(n+1) := by
    have : (0:ℝ) < d := by exact_mod_cast hp
    positivity
  constructor
  · intro h
    simp only [psg, Bool.and_eq_true, Nat.blt_eq] at h
    have h3 : 0 < zz u d e - zz u d a * zz u d b :=
      s1 (by exact_mod_cast h.1) (by exact_mod_cast h.2)
    have h4 : (0:ℝ) < ((zz u d e - zz u d a * zz u d b : ℤ):ℝ) := by exact_mod_cast h3
    rw [hval] at h4
    exact (mul_pos_iff_of_pos_left hdp).1 h4
  · intro h
    simp only [nsg, Nat.blt_eq] at h
    have h3 : zz u d e - zz u d a * zz u d b < 0 := s2 (by exact_mod_cast h)
    have h4 : ((zz u d e - zz u d a * zz u d b : ℤ):ℝ) < 0 := by exact_mod_cast h3
    rw [hval] at h4
    by_contra hc
    exact absurd (mul_nonneg hdp.le (not_lt.1 hc)) (not_le.2 h4)

theorem nf_spec (n : ℕ) (e a b : List ℤ) (k : (ℕ × ℕ → ℕ × ℕ → Bool) → Bool)
    (he : e.length = n+1) (hab : a.length + b.length = n+1) (h : nf n e a b k = true) :
    ∃ f, NS f (toP e - toP a * toP b) ∧ k f = true := by
  rw [nf, frcN_eq, frcN_eq, frcN_eq, frc_eq, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨_, ?_, h3⟩
  intro p q hp hq h4
  simp only [ng, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h4
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h4
  have h1' : 2*((sm e + sm a * sm b) * ((Nat.pow 2 (n+1) : ℕ):ℤ)^(n+1)) <
      ((Nat.pow 2 ((n+1)*(n+1)+320) : ℕ):ℤ) := by
    rw [← Nat.cast_pow]; exact h1
  have hP := Int.toNat_of_nonneg h2
  have sp := sgn_spec n e a b _ _ _ he hab hP h1' p hp a1 a2
  have sq := sgn_spec n e a b _ _ _ he hab hP h1' q hq a3 a4
  rcases a5 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact mul_neg_of_pos_of_neg (sp.1 b1) (sq.2 b2)
  · exact mul_neg_of_neg_of_pos (sp.2 b1) (sq.1 b2)

theorem ltp_spec (p q : ℕ × ℕ) (h : ltp p q = true) : 0 < p.2 ∧ 0 < q.2 ∧ vl p < vl q ∧ vl q < 0 := by
  simp only [ltp, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 : (0:ℝ) < p.2 := by exact_mod_cast h1
  have e2 : (0:ℝ) < q.2 := by exact_mod_cast h2
  have e3 : (0:ℝ) < q.1 := by exact_mod_cast h3
  have e4 : (q.1:ℝ)*p.2 < p.1*q.2 := by exact_mod_cast h4
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold vl
    rw [div_lt_div_iff₀ e1 e2]; linarith
  · unfold vl
    exact div_neg_of_neg_of_pos (by linarith) e2

theorem chk_spec (g g' : ℝ[X]) (f f' : ℕ × ℕ → ℕ × ℕ → Bool) (hf : NS f g) (hf' : NS f' g')
    (m : ℕ) : ∀ l, chk f f' m l = true →
    ∃ p rest, l = p::rest ∧ ∃ r : Fin m → ℝ, ∃ s : Fin (m+1) → ℝ,
      StrictMono r ∧ StrictMono s ∧ (∀ i, r i < 0) ∧ (∀ j, s j < 0) ∧
      (∀ i, g.eval (r i) = 0) ∧ (∀ j, g'.eval (s j) = 0) ∧
      (∀ i : Fin m, s i.castSucc < r i ∧ r i < s i.succ) ∧ vl p < s 0 := by
  induction m with
  | zero =>
    intro l h
    match l, h with
    | [p, q], h =>
      rw [chk, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := ltp_spec p q h.1
      obtain ⟨c, c1, c2, c3⟩ := ivt_root _ _ _ h3 (hf' p q h1 h2 h.2)
      refine ⟨p, [q], rfl, Fin.elim0, fun _ => c, fun i => i.elim0, ?_, fun i => i.elim0,
        fun _ => by linarith, fun i => i.elim0, fun _ => c3, fun i => i.elim0, c1⟩
      intro i j hij
      exact absurd hij (by have := i.2; have := j.2; rw [Fin.lt_def]; omega)
  | succ m ih =>
    intro l h
    match l, h with
    | p::q::t::rest, h =>
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h
      obtain ⟨h1, h2, h3, h4⟩ := ltp_spec p q a1
      obtain ⟨k1, k2, k3, k4⟩ := ltp_spec q t a3
      obtain ⟨c, c1, c2, c3⟩ := ivt_root _ _ _ h3 (hf' p q h1 h2 a2)
      obtain ⟨e, e1, e2, e3⟩ := ivt_root _ _ _ k3 (hf q t k1 k2 a4)
      obtain ⟨p', rest', hl, r, s, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ih _ a5
      rw [List.cons.injEq] at hl
      obtain ⟨rfl, _⟩ := hl
      have hs0 : ∀ j, s 0 ≤ s j := fun j => b2.monotone (Fin.zero_le j)
      have her : ∀ i, e < r i := fun i => by
        have := (b7 i).1; have := hs0 i.castSucc; linarith
      refine ⟨p, q::t::rest, rfl, Fin.cons e r, Fin.cons c s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c1⟩
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact absurd h (lt_irrefl _)
        · intro _; simpa using her j
        · intro h; exact absurd h (by simp)
        · intro h; simpa using b1 (Fin.succ_lt_succ_iff.1 h)
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact absurd h (lt_irrefl _)
        · intro _; have := hs0 j; simp only [Fin.cons_zero, Fin.cons_succ]; linarith
        · intro h; exact absurd h (by simp)
        · intro h; simpa using b2 (Fin.succ_lt_succ_iff.1 h)
      · intro i; refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero]; linarith
        · simpa using b3 i
      · intro i; refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero]; linarith
        · simpa using b4 i
      · intro i; refine Fin.cases ?_ (fun i => ?_) i
        · simpa using e3
        · simpa using b5 i
      · intro i; refine Fin.cases ?_ (fun i => ?_) i
        · simpa using c3
        · simpa using b6 i
      · intro i; refine Fin.cases ?_ (fun i => ?_) i
        · have e9 : (Fin.succ 0 : Fin (m+1+1)) = (0 : Fin (m+1)).succ := rfl
          rw [Fin.castSucc_zero, e9]
          simp only [Fin.cons_zero, Fin.cons_succ]
          constructor <;> linarith
        · have e9 : (i.succ : Fin (m+1)).castSucc = i.castSucc.succ := rfl
          rw [e9]; simp only [Fin.cons_succ]; exact b7 i

theorem loop_spec (cs : List (List (ℕ × ℕ))) : ∀ (n : ℕ) (T : List (List ℤ)) (f : ℕ × ℕ → ℕ × ℕ → Bool),
    3 ≤ n → (∀ i ≤ n, toP (T.getD i []) = E (n-i) ∧ (T.getD i []).length = n-i+1) →
    NS f (W n) → loop cs n T f = true →
    ∀ j < cs.length, Goal (n-1+j) := by
  induction cs with
  | nil => intro n T f _ _ _ _ j hj; simp at hj
  | cons c cs ih =>
    intro n T f hn hT hw h
    rw [loop, frcL_eq] at h
    set e := stepL n 0 0 (T.getD 0 []) with he
    have hE : toP e = E (n+1) := by
      rw [he, toP_step, (hT 0 (by omega)).1, Nat.sub_zero, E]
      simp only [Int.cast_natCast, Int.cast_zero, mul_zero, sub_zero, map_zero, zero_mul]
      ring
    have hT' : ∀ i ≤ n+1, toP ((e::T).getD i []) = E (n+1-i) ∧
        ((e::T).getD i []).length = n+1-i+1 := by
      intro i hi
      cases i with
      | zero =>
        refine ⟨by simpa using hE, ?_⟩
        rw [List.getD_cons_zero, he, stepL_len, (hT 0 (by omega)).2, Nat.sub_zero, Nat.sub_zero]
      | succ i =>
        have e1 : n+1-(i+1) = n-i := by omega
        rw [List.getD_cons_succ, e1]
        exact hT i (by omega)
    obtain ⟨f', hf', h⟩ := nf_spec (n+1) _ _ _ _
      (by have := (hT' 0 (by omega)).2; simpa using this)
      (by rw [(hT' _ (by omega)).2, (hT' _ (by omega)).2]; omega) h
    have hW : NS f' (W (n+1)) := by
      rw [hE, (hT' _ (by omega)).1, (hT' _ (by omega)).1] at hf'
      have e1 : n+1-(n+1-n/2) = (n+1-1)/2 := by omega
      have e2 : n+1-(n+1-(n+1)/2) = (n+1)/2 := by omega
      rw [e1, e2] at hf'
      exact hf'
    rw [Bool.and_eq_true] at h
    intro j hj
    cases j with
    | succ j =>
      have := ih (n+1) (e::T) f' (by omega) hT' hW h.2 j (by simpa using hj)
      have e1 : n-1+(j+1) = n+1-1+j := by omega
      rw [e1]; exact this
    | zero =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      obtain ⟨p, rest, _, r, s, b1, b2, b3, b4, b5, b6, b7, _⟩ :=
        chk_spec _ _ f f' hw hW m c h.1
      show Goal m
      refine ⟨r, s, b1, b2, b3, b4, ?_, ?_, b7⟩
      · obtain ⟨g1, g2, _⟩ := V_monic m (by omega)
        rw [W_V (m+1) (by omega)]
        congr 1
        refine prod_of_roots m _ g1 g2 r b1 (fun i => ?_)
        have := b5 i
        rw [W_V (m+1) (by omega), eval_mul, eval_X] at this
        exact (mul_eq_zero.1 this).resolve_left (b3 i).ne
      · obtain ⟨g1, g2, _⟩ := V_monic (m+1) (by omega)
        rw [W_V (m+2) (by omega)]
        congr 1
        refine prod_of_roots (m+1) _ g1 g2 s b2 (fun i => ?_)
        have := b6 i
        rw [W_V (m+1+1) (by omega), eval_mul, eval_X] at this
        exact (mul_eq_zero.1 this).resolve_left (b4 i).ne

def dec (w : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k+1, N => frcN (Nat.mod N (Nat.pow 2 w)) fun a =>
    frcN (Nat.div N (Nat.pow 2 w)) fun M =>
    frcN (Nat.mod M (Nat.pow 2 w)) fun b =>
    (a,b) :: dec w k (Nat.div M (Nat.pow 2 w))

def cert : List (List (ℕ × ℕ)) := [
  dec 4 6 0x913121121319,
  dec 5 8 0xb852118441088230a437,
  dec 6 10 0xcc15c11410c1081042043045057073,
  dec 7 12 0xda0598112042810404182040c082021408902cc0ed,
  dec 8 14 0xe4016d010e0109010401020103020203010201040109010e016d01e4,
  dec 9 16 0xeb805c8010c0041c010280408010100406020100c020200810020500838021800b9003d7,
  dec 10 18 0xf0c0175c010980106001020010140100c010080100c0200803004020040300405004080041800426005d7007c3,
  dec 11 20 0xf4c005e180107a0041300101800404001008004018010040040180200400c0080200200c008040020200080c0020980083d002f0c00fa6,
  dec 12 22 0xf7a0017a600105f00103d00101100100c00100600100400100300100200100300200200300100200100300100400100600100c00101100103d00105f0017a6001f7a,
  dec 13 24 0xf9c8005ef400104a80040be00100c0004022001004000400c001002000400600100100040080030018010002002000800c00200400080180020080008044002018000817c002095000bde8003f39,
  dec 14 26 0xfb5c0017ce4001039c00102540010084001006000100280010020001001400100100010008001000c0020010003000c00400080030004002000400400040050004008000400a00040180004021000409500040e70005f390007ed7,
  dec 15 28 0xfc8a0005f6b800102cc00040738001005c00040108001001c00040050001000c0004002800100060004001000100060008002000300060010001000300020008000800300020014000800600020028000800e00020084000802e0002039c00081660002fb5c000fe45,
  dec 16 30 0xfd6900017e450001022600010166000100410001002e000100120001000e000100070001000600010004000100030001000200010003000200040003000300040002000300010002000100030001000400010006000100070001000e000100120001002e00010041000101660001022600017e450001fd69,
  dec 17 32 0xfe1000005fad2000101a600004044c0001002c8000400820001000c0000400240001000500004000e00010002800040008000100018000400040001000180008000a000400020001400040003000080008000200030000800100002000500008001c0002000a00008004800020018000080104000200590000808980002034c0000bf5a40003fc20,
  dec 18 34 0xfe8c800017f080000101428000100d300001001ec00010016400010007c00010006000010003000010002800010001800010001400010000c00010001400020000800010000c000200014000400010000500008000300004000200008000500004000300004000500004000600004000a00004000c00004001800004001f00004005900004007b00004034c00004050a00005fc2000007fa32,
  dec 19 36 0xfee9c00005fd190000100f5e000040285000010015200004003d800010005000004000f800010001e000040006000010000e0000400030000100008000040001800010000a00008000100001000060000800028000400008000140001000030000200008000100005000020000c0000800040000200018000080007000020003000008000f000020007c00008002800002001ec0000800a900002014280000807af00002fe8c80000ff74e,
  dec 20 38 0xff2f9000017f74e0000100bb200001007af00001000e700001000a9000010003400001000280000100013000010000f00001000090000100007000010000500001000040000100003000010000500002000020000100003000020000500004000040000500002000030000100002000020000500001000030000100004000010000500001000070000100009000010000f00001000130000100028000010003400001000a900001000e700001007af0000100bb2000017f74e00001ff2f9,
  dec 21 40 0xff63c800005fe5f200001008e200000401764000010009e000004001ce000010002180000400068000010000c0000040002600001000058000040001200001000030000040000a00001000020000040000600001000010000040000a00003000018000080000a000040000200001400004000030000180001400002000020000080000c000020000400000800014000020000600000800024000020000b0000080004c0000200018000008000d000002000430000080039c000020013c00000802ec800002011c400000bfcbe400003fec79,
  dec 22 42 0xff8ae4000017fb1e400001006bc400001004710000010006b8000010004f0000010001580000100010c0000100007400001000060000010000340000100002c0000100001c00001000018000010000100000100001c0000200000c00001000008000010000140000300000c0000200001400004000010000050000080000300000c000050000040000200000400003000008000070000040000400000400006000004000070000040000b0000040000d000004000180000040001d00000400043000004000560000040013c000004001ae000004011c400000401af1000005fec79000007fe2b9,
  dec 23 44 0xffa836000005ff15c80000100519c00000400d78800001000492000004000d70000010000de0000040002b0000010000480000040000e800001000020000004000068000010000120000040000380000100000a0000040000200000100000600000400002800002000004000004000028000030000060000080000300000500000a0000180000100000300000600001400000800002000004000014000008000030000020000100000080000500000200001c0000080000900000200003400000800010000002000074000008000240000020001580000080006f0000020006b800000800249000002006bc4000008028ce000002ff8ae400000ffd41b,
  dec 24 46 0xffbe2d0000017fd41b000001003dba0000010028ce00000100031a00000100024900000100008e00000100006f00000100002d00000100002400000100001400000100001000000100000a00000100000900000100000600000100000500000100000400000100000300000100000500000200000200000100000300000200000400000300000600000500000500000600000300000400000200000300000100000200000200000500000100000300000100000400000100000500000100000600000100000900000100000a00000100001000000100001400000100002400000100002d00000100006f00000100008e00000100024900000100031a0000010028ce000001003dba0000017fd41b000001ffbe2d,
  dec 25 48 0xffcea50000005ff7c5a000001002ea38000004007b7400000100021a000000400063400000100005a800000400011c00000100001c000000400005a00000100000c00000040000280000010000060000004000014000001000003800000400000c0000010000028000004000008000001000001800000400000a0000020000010000004000006000002000002000000c00000c0000050000028000018000006000004000001000000c000002000002000001000001400000200000300000080000100000020000050000008000018000002000007000000800002800000200000c000000800005000000200001800000080000b400000200003800000080002380000020000b50000008000c68000002000434000000800f6e8000002005d47000000bfef8b4000003ff9d4a,
  dec 26 50 0xffdafd80000017fe75280000010023350000001001751c00000100016c000000100010d0000001000039c00000100002d4000001000011400000100000e000000100000700000010000060000001000003800000100000300000010000020000001000001c000001000001400000100000240000020000010000001000000c00000100000140000020000008000001000000c000002000001000000300000180000050000014000006000000c000004000000800000300000040000020000008000005000000400000300000040000040000008000009000000400000500000040000070000004000008000000400000c000000400000e0000004000018000000400001c0000004000038000000400004500000040000b500000040000e7000000400043400000040005b00000004005d470000004008cd40000005ff9d4a0000007ff6bf6,
  dec 27 52 0xffe43f20000005ffb5fb0000001001a8ea000000400466a00000010000f6000000040002d80000001000024e0000004000073800000100000a8000000400002280000010000044000000400000e0000001000002200000040000070000001000001400000040000040000001000000c000000400000280000010000008000000400000380000020000006000000400000380000030000004000000400000180000020000008000000c0000038000006000000c000001c00000180000040000004000000c00000080000020000006000001c00000080000030000004000001c000000800000400000020000014000000800000600000020000020000000800000a0000002000003800000080000110000002000007000000080000220000002000011400000080000540000002000039c0000008000127000000200016c000000080007b000000020023350000000800d4750000002ffdafd8000000fff21f9,
  dec 28 54 0xffeb2ff00000017ff21f90000001001404b0000001000d47500000010000a61000000100007b000000010000177000000100001270000001000006700000010000054000000100000290000001000002200000010000014000000100000110000001000000b0000001000000a0000001000000700000010000006000000100000050000001000000400000010000003000000100000050000002000000200000010000007000000400000030000002000000400000030000007000000600000060000007000000300000040000002000000300000040000007000000100000020000002000000500000010000003000000100000040000001000000500000010000006000000100000070000001000000a0000001000000b0000001000001100000010000014000000100000220000001000002900000010000054000000100000670000001000012700000010000177000000100007b000000010000a610000001000d4750000001001404b00000017ff21f90000001ffeb2ff,
  dec 29 56 0xfff064400000005ffd65fe0000001000f14a000000040028096000000100007000000000400014c2000000100000ee8000000400002ee0000001000003f8000000400000ce000000100000188000000400000520000001000000c000000040000028000000100000068000000400000160000001000000400000004000000e000000100000028000000400000120000002000000200000004000000600000010000002800000080000004000000100000028000000c0000006000000200000020000000c000000e000000600000030000001c0000006000000400000010000000c000000600000050000000800000080000004000000500000008000000c000000200000040000001000000240000002000000500000008000001c0000002000000800000008000002c0000002000000d000000080000050000000200000180000000800000a40000002000003100000008000019c0000002000007f0000000800005dc000000200001dd00000008000298400000020000e0000000008005012c0000002001e2940000000bffacbfc0000003ffe0c88,
  dec 30 58 0xfff44b5c00000017ff832200000001000b5ad4000000100078a50000000100004b7800000010000380000000010000097400000010000077400000010000026c0000001000001fc0000001000000e80000001000000c400000010000007000000010000006000000010000003c00000010000003400000010000002400000010000002000000010000001800000010000001400000010000001000000010000001c00000020000000c00000010000001400000020000000800000010000001400000030000000c00000020000001000000030000001c00000060000001800000070000000c00000040000000800000030000000c000000500000004000000200000008000000500000004000000300000008000000700000004000000400000004000000500000004000000600000004000000800000004000000900000004000000d00000004000000f00000004000001800000004000001c00000004000003100000004000003a00000004000007f00000004000009b0000000400001dd00000004000025d000000040000e000000000400012de00000004001e29400000004002d6b500000005ffe0c8800000007ffd12d7,
  dec 31 60 0xfff7389e00000005ffe896b8000000100088bac000000040016b5a80000001000032d200000004000096f00000001000005fe00000004000012e800000010000017a00000004000004d800000010000008c00000004000001d000000010000004200000004000000e00000001000000240000000400000078000000100000016000000040000004800000010000000e000000040000003000000010000000a000000040000002000000010000000e000000080000001800000010000000a000000080000001000000010000000a0000000c000000180000002000000080000000c0000003800000060000000c0000001c000000180000004000000040000000c0000001800000050000000200000008000000100000005000000020000000c00000010000000700000002000000100000000800000050000000200000018000000080000007000000020000002400000008000000b000000020000003c000000080000012000000020000007000000008000002100000002000000e8000000080000046000000020000026c0000000800000bd00000002000009740000000800002ff0000000200004b7800000008000196900000002000b5ad40000000800445d600000002fff44b5c0000000fffb9c4f,
  dec 32 62 0xfff96a85000000017ffb9c4f0000000100066dc600000001000445d60000000100002231000000010000196900000001000003cc00000001000002ff00000001000000e700000001000000bd000000010000005300000001000000460000000100000026000000010000002100000001000000140000000100000012000000010000000c000000010000000b0000000100000008000000010000000700000001000000060000000100000005000000010000000400000001000000070000000200000003000000010000000500000002000000020000000100000005000000030000000300000002000000040000000300000007000000060000000600000007000000030000000400000002000000030000000300000005000000010000000200000002000000050000000100000003000000020000000700000001000000040000000100000005000000010000000600000001000000070000000100000008000000010000000b000000010000000c00000001000000120000000100000014000000010000002100000001000000260000000100000046000000010000005300000001000000bd00000001000000e700000001000002ff00000001000003cc0000000100001969000000010000223100000001000445d60000000100066dc6000000017ffb9c4f00000001fff96a85,
  dec 33 64 0xfffb0fec000000005fff2d50a000000010004d5aa800000004000cdb8c00000001000016fd00000000400004462000000010000026780000000400000798000000010000008d000000004000001ce0000000100000031800000004000000a600000001000000160000000040000004c000000010000000c00000000400000028000000010000000700000000400000018000000010000000480000000400000010000000010000000300000000400000016000000020000000280000000400000008000000010000000180000000400000010000000030000000280000000800000004000000010000000280000000c00000006000000020000000200000000c00000010000000070000000380000002000000006000000040000000100000000c00000006000000050000000080000000800000004000000050000000180000002000000002000000030000000080000001000000002000000050000000100000002c000000020000000600000000800000020000000020000000900000000800000030000000020000000e00000000800000050000000020000001800000000800000098000000020000002c0000000080000014c00000002000000630000000080000039c000000020000011a00000000800000f3000000002000004cf000000008000088c40000000200002dfa0000000080019b718000000020009ab5500000000bffe5aa1400000003fff61fd8,
  dec 34 66 0xfffc4bf58000000017ffd87f60000000010003a277c0000000100026ad540000000100000f7240000000100000b7e8000000010000018540000000100000133c0000000100000056000000001000000468000000010000001d40000000100000018c000000010000000d0000000010000000b00000000100000006c00000001000000060000000010000000400000000100000003800000001000000028000000010000000240000000100000001c000000010000000180000000100000001400000001000000024000000020000000100000000100000000c000000010000000140000000200000001c00000003000000008000000010000000140000000300000000c00000002000000014000000040000000200000000700000001c00000008000000010000000050000000080000000300000000c000000050000000040000000200000000c0000000700000000800000005000000004000000030000000040000000400000000800000009000000004000000050000000040000000600000000400000007000000004000000090000000040000000a0000000040000000e00000000400000010000000004000000180000000040000001b0000000040000002c0000000040000003400000000400000063000000004000000750000000040000011a00000000400000158000000004000004cf0000000040000061500000000400002dfa00000000400003dc90000000040009ab55000000004000e89df000000005fff61fd8000000007fff12fd6,
  dec 35 68 0xfffd38faa000000005fff897eb0000000010002bb53a000000004000744ef80000000100000a5fa00000000400001ee4800000001000000f600000000040000030a800000001000000344000000004000000ac0000000010000001160000000040000003a8000000010000000780000000040000001a00000000100000003e0000000040000000d80000000100000002400000000400000008000000001000000018000000004000000050000000010000000100000000040000000380000000100000000c00000000400000002800000001000000008000000004000000038000000020000000060000000040000000280000000200000000e00000000c0000000100000000100000000a00000000c0000000180000000200000000a0000000100000000400000000700000000e0000000200000000200000000500000000400000000c00000001800000005000000002000000008000000018000000070000000040000000140000000080000000300000000400000001c000000008000000040000000020000000140000000080000000600000000200000001c000000008000000080000000020000000280000000080000000c0000000020000000400000000080000001200000000200000006c0000000080000001f0000000020000000d00000000080000003c0000000020000001d40000000080000008b000000002000000560000000008000001a2000000002000001854000000008000007b000000000200000f724000000008000052fd0000000020003a277c0000000080015da9d000000002fffc4bf5800000000fffe9c7d5,
  dec 36 70 0xfffdeabd70000000017ffe9c7d500000000100020d79e00000000100015da9d000000001000006f680000000010000052fd0000000010000009b60000000010000007b00000000010000001fd0000000010000001a20000000010000000a500000000100000008b00000000100000004600000000100000003c00000000100000002400000000100000001f00000000100000001500000000100000001200000000100000000d00000000100000000c00000000100000000900000000100000000800000000100000000600000000100000000b00000000200000000500000000100000000400000000100000000700000000200000000300000000100000000500000000200000000900000000400000000200000000100000000500000000300000000300000000200000000500000000400000000800000000700000000700000000800000000400000000500000000200000000300000000300000000500000000100000000200000000400000000900000000200000000500000000100000000300000000200000000700000000100000000400000000100000000500000000200000000b00000000100000000600000000100000000800000000100000000900000000100000000c00000000100000000d00000000100000001200000000100000001500000000100000001f00000000100000002400000000100000003c00000000100000004600000000100000008b0000000010000000a50000000010000001a20000000010000001fd0000000010000007b00000000010000009b60000000010000052fd000000001000006f6800000000100015da9d00000000100020d79e0000000017ffe9c7d5000000001fffdeabd7,
  dec 37 72 0xfffe700ee0000000005fffbd57ae00000000100018ac29000000000400041af3c000000001000004abe000000000400000ded0000000001000000621000000000400000136c00000000100000013500000000040000003fa000000001000000061800000000400000014a000000001000000029000000000400000008c000000001000000014800000000400000004800000000100000000c000000000400000002a000000001000000007800000000400000001a0000000010000000050000000004000000012000000001000000003800000000400000000c00000000100000000280000000040000000120000000020000000020000000004000000014000000003000000001800000000400000000a000000002000000001000000000400000000e0000000040000000018000000008000000008000000003000000002800000001000000001200000000800000000400000000240000000080000000050000000018000000010000000004000000003000000002000000001c0000000020000000020000000010000000014000000002000000003000000001800000002800000000200000000400000000100000000240000000020000000050000000008000000018000000002000000007000000000800000002400000000200000000a000000000800000003400000000200000000f00000000080000000540000000020000000180000000008000000090000000002000000029000000000800000011800000000200000005200000000080000002940000000020000000c300000000080000007f400000000200000026a00000000080000026d8000000002000000c42000000000800001bda000000000200000957c0000000008000835e78000000002000315852000000000bfff7aaf5c000000003fffce01dc,
  dec 38 74 0xfffed40b9c0000000017fff38077000000000100012881240000000010000c5614800000000100000321fc00000000100000255f00000000010000003ddc00000000100000031080000000010000000bbc00000000100000009a8000000001000000039c000000001000000030c000000001000000017c000000001000000014800000000100000000bc00000000100000000a4000000001000000006c00000000100000000600000000010000000044000000001000000003c000000001000000002c00000000100000000280000000010000000020000000001000000001c000000001000000001800000000100000000140000000010000000010000000001000000001c000000002000000000c0000000010000000020000000003000000001400000000200000000080000000010000000014000000003000000000c00000000200000000100000000030000000014000000004000000002400000000800000000200000000090000000010000000005000000000c0000000040000000008000000003000000000c00000000500000000040000000020000000008000000005000000000c0000000080000000004000000003000000000800000000700000000040000000040000000004000000005000000000400000000600000000040000000070000000004000000008000000000400000000a000000000400000000b000000000400000000f00000000040000000110000000004000000018000000000400000001b0000000004000000029000000000400000002f0000000004000000052000000000400000005f00000000040000000c300000000040000000e7000000000400000026a00000000040000002ef0000000004000000c420000000004000000f77000000000400000957c000000000400000c87f000000000400031585200000000040004a20490000000005fffce01dc0000000007fffb502e7,
  dec 39 76 0xffff1f08f60000000005fffda817380000000010000deaae000000000040002510248000000001000002199c000000000400000643f8000000001000000270200000000040000007bb800000000100000007200000000004000000177800000000100000002240000000004000000073800000000100000000de000000000400000002f8000000001000000006c00000000040000000178000000001000000003c000000000400000000d8000000001000000002600000000040000000088000000001000000001800000000040000000058000000001000000001200000000040000000040000000001000000000c00000000040000000058000000002000000000a00000000040000000020000000001000000000e00000000080000000018000000001000000000a00000000080000000038000000003000000000400000000040000000028000000003000000000600000000080000000020000000003000000000a000000001000000000480000000080000000010000000002400000000200000000050000000006000000001000000000100000000030000000006000000001400000000080000000020000000006000000001c00000000100000000050000000002000000000c00000000100000000070000000002000000001000000000080000000050000000004000000002c00000000080000000060000000002000000002000000000080000000090000000002000000002c000000000800000000c0000000002000000004400000000080000000130000000002000000006c000000000800000001e000000000200000000bc00000000080000000360000000002000000017c000000000800000006f0000000002000000039c000000000800000011200000000020000000bbc000000000800000039000000000020000003ddc0000000008000001381000000000200000321fc0000000008000010cce0000000002000128812400000000080006f55700000000002fffed40b9c000000000ffff8f847b,
  dec 40 78 0xffff5746dd00000000017fff8f847b00000000010000a7316d000000000100006f55700000000001000001684000000000010000010cce000000000100000018950000000001000000138100000000010000000452000000000100000003900000000001000000014300000000010000000112000000000100000000800000000001000000006f0000000001000000003e00000000010000000036000000000100000000220000000001000000001e00000000010000000015000000000100000000130000000001000000000e0000000001000000000c0000000001000000000a000000000100000000090000000001000000000700000000010000000006000000000100000000050000000001000000000900000000020000000004000000000100000000070000000002000000000300000000010000000005000000000200000000070000000003000000000200000000010000000005000000000300000000030000000002000000000400000000030000000005000000000400000000090000000008000000000800000000090000000004000000000500000000030000000004000000000200000000030000000003000000000500000000010000000002000000000300000000070000000002000000000500000000010000000003000000000200000000070000000001000000000400000000020000000009000000000100000000050000000001000000000600000000010000000007000000000100000000090000000001000000000a0000000001000000000c0000000001000000000e00000000010000000013000000000100000000150000000001000000001e00000000010000000022000000000100000000360000000001000000003e0000000001000000006f0000000001000000008000000000010000000112000000000100000001430000000001000000039000000000010000000452000000000100000013810000000001000000189500000000010000010cce00000000010000016840000000000100006f557000000000010000a7316d00000000017fff8f847b0000000001ffff5746dd,
  dec 41 80 0xffff81753a80000000005fffeae8dba000000000100007d85de0000000000400014e62da0000000001000000f15200000000004000002d08000000000010000000f7c80000000004000000312a0000000001000000029e8000000000400000008a4000000000100000000bf0000000000400000002860000000001000000004a8000000000400000001000000000001000000002380000000004000000007c000000000100000000138000000000400000000440000000001000000000c00000000004000000002a0000000001000000000780000000004000000001c000000000100000000058000000000400000000140000000001000000000400000000004000000000e0000000001000000000300000000004000000000a0000000001000000000200000000004000000001600000000030000000003800000000080000000006000000000100000000028000000000800000000120000000004000000000100000000004000000000a000000000300000000018000000000800000000080000000003000000000280000000010000000001400000000090000000004800000000280000000008000000000500000000018000000001000000000040000000003000000000180000000014000000000200000000020000000002000000000240000000004000000000500000000008000000000c0000000004000000000700000000018000000002c000000000200000000040000000000800000000140000000002000000000600000000008000000001c000000000200000000080000000000800000000280000000002000000000b0000000000800000000380000000002000000000f00000000008000000005400000000020000000018000000000080000000088000000000200000000270000000000800000000f8000000000200000000470000000000800000002000000000002000000009500000000008000000050c0000000002000000017e0000000000800000011480000000002000000053d00000000008000000625400000000020000001ef900000000008000005a1000000000002000001e2a40000000000800029cc5b400000000020000fb0bbc0000000000bfffd5d1b740000000003ffff02ea75,
  dec 42 82 0xffffa117f7800000000017fffc0ba9d4000000000100005e3a3d0000000000100003ec2ef00000000001000000a19a4000000000100000078a90000000000100000009c04000000000100000007be40000000001000000019640000000001000000014f400000000010000000070c0000000001000000005f80000000001000000002b400000000010000000025400000000010000000014400000000010000000011c0000000001000000000b000000000010000000009c00000000010000000006c00000000010000000006000000000010000000004400000000010000000003c00000000010000000003000000000010000000002c00000000010000000002000000000010000000003c00000000020000000001800000000010000000002c00000000020000000001400000000010000000001000000000010000000001c00000000020000000003400000000040000000000c00000000010000000001400000000020000000002400000000040000000000800000000010000000001400000000030000000000c000000000200000000010000000000300000000014000000000400000000028000000000900000000024000000000a0000000001000000000050000000000c00000000040000000000800000000030000000000c000000000500000000004000000000200000000010000000000900000000008000000000500000000004000000000300000000010000000000d00000000008000000000700000000004000000000400000000004000000000500000000008000000000b00000000004000000000600000000008000000000f00000000004000000000800000000004000000000b00000000004000000000c00000000004000000000f00000000004000000001100000000004000000001800000000004000000001b00000000004000000002700000000004000000002c0000000000400000000470000000000400000000510000000000400000000950000000000400000000ad00000000004000000017e0000000000400000001c300000000004000000053d000000000040000000659000000000040000001ef900000000004000000270100000000004000001e2a4000000000040000028669000000000040000fb0bbc00000000004000178e8f400000000005ffff02ea7500000000007fffe845fde,
  dec 43 84 0xffffb8d200400000000005ffff422fef00000000001000046ba384000000000040000bc747a000000000010000006c2fe00000000004000001433480000000001000000062320000000000400000013808000000000100000000f6000000000004000000032c80000000001000000004280000000000400000000e1800000000010000000019000000000004000000005680000000001000000000ba0000000000400000000288000000000100000000064000000000040000000016000000000010000000003c00000000004000000000d8000000000100000000026000000000040000000008800000000010000000001a0000000000400000000060000000000100000000012000000000040000000004000000000010000000000e000000000040000000003000000000010000000000a00000000004000000000480000000002000000000080000000000400000000038000000000200000000006000000000040000000004000000000030000000000a00000000008000000000580000000005000000000040000000000400000000028000000000300000000006000000000080000000002000000000030000000000a000000000100000000005000000000090000000001200000000028000000000200000000005000000000060000000001000000000010000000000300000000006000000000140000000000800000000020000000000a0000000002c0000000001000000000050000000000600000000020000000000080000000003000000000040000000001c000000000080000000004000000000040000000002400000000008000000000500000000002000000000180000000000800000000070000000000200000000020000000000080000000009000000000020000000003000000000008000000000d0000000000200000000044000000000080000000013000000000020000000006c00000000008000000001e00000000002000000000b0000000000080000000032000000000020000000014400000000008000000005d00000000002000000002b40000000000800000000c8000000000020000000070c00000000008000000021400000000002000000019640000000000800000007b00000000000200000009c0400000000008000000311900000000002000000a19a400000000008000003617f0000000000200005e3a3d000000000008000235d1c200000000002ffffa117f780000000000ffffdc69002,
  dec 44 86 0xffffca9d83e000000000017fffdc690020000000000100003515594000000000010000235d1c20000000000100000048684000000000010000003617f0000000000100000003dc90000000000100000003119000000000010000000094f00000000001000000007b00000000000100000000274000000000010000000021400000000001000000000e700000000001000000000c8000000000010000000006a000000000010000000005d000000000010000000003800000000001000000000320000000000100000000021000000000010000000001e00000000001000000000150000000000100000000013000000000010000000000e000000000010000000000d000000000010000000000a00000000001000000000090000000000100000000008000000000010000000000700000000001000000000060000000000100000000005000000000010000000000900000000002000000000040000000000100000000007000000000020000000000300000000001000000000050000000000200000000007000000000030000000000200000000001000000000090000000000500000000005000000000030000000000300000000002000000000040000000000300000000006000000000050000000000a00000000009000000000090000000000a00000000005000000000060000000000300000000004000000000020000000000300000000003000000000050000000000500000000009000000000010000000000200000000003000000000070000000000200000000005000000000010000000000300000000002000000000070000000000100000000004000000000020000000000900000000001000000000050000000000100000000006000000000010000000000700000000001000000000080000000000100000000009000000000010000000000a000000000010000000000d000000000010000000000e00000000001000000000130000000000100000000015000000000010000000001e000000000010000000002100000000001000000000320000000000100000000038000000000010000000005d000000000010000000006a00000000001000000000c800000000001000000000e70000000000100000000214000000000010000000027400000000001000000007b0000000000010000000094f00000000001000000031190000000000100000003dc9000000000010000003617f0000000000100000048684000000000010000235d1c20000000000100003515594000000000017fffdc6900200000000001ffffca9d83e,
  dec 45 88 0xffffd7f624f800000000005ffff953b07c00000000001000027d676080000000000400006a2ab28000000000010000003072c00000000000400000090d0800000000001000000026dd00000000000400000007b9200000000001000000005a18000000000040000000129e0000000000100000000172000000000004000000004e80000000000100000000086000000000004000000001ce000000000010000000003c800000000004000000000d4000000000010000000001f80000000000400000000070000000000010000000001280000000000400000000042000000000010000000000c0000000000040000000002a00000000001000000000080000000000040000000001c00000000001000000000058000000000040000000001400000000001000000000040000000000040000000001e00000000002000000000030000000000040000000001600000000002000000000028000000000040000000001a00000000003000000000020000000000040000000001400000000003000000000018000000000040000000000a000000000020000000000380000000000c0000000000400000000001000000000038000000000100000000000a00000000003000000000018000000000080000000000800000000003000000000030000000000140000000001400000000009000000000048000000000280000000000a000000000060000000000180000000001000000000004000000000030000000000180000000001400000000008000000000070000000000080000000000800000000006000000000070000000000100000000001400000000002000000000030000000000180000000002800000000002000000000040000000000180000000003400000000002000000000050000000000100000000002c00000000002000000000060000000000100000000003c000000000020000000000800000000000800000000028000000000020000000000b000000000008000000000380000000000200000000010000000000008000000000540000000000200000000018000000000008000000000840000000000200000000025000000000008000000000e0000000000020000000003f000000000008000000001a800000000002000000000790000000000080000000039c000000000020000000010c000000000008000000009d000000000002000000002e40000000000080000000253c0000000000200000000b430000000000080000000f7240000000000200000004dba00000000000800000121a100000000000200000060e580000000000080000d4556500000000000200004facec100000000000bffff2a760f800000000003ffffafec49f,
  dec 46 90 0xffffe1f89ce4000000000017fffebfb127c0000000000100001de5244c00000000001000013eb3b04000000000010000002068d000000000001000000183960000000000010000000186fc000000000010000000136e80000000000100000000368000000000001000000002d0c00000000001000000000da000000000001000000000b90000000000010000000004d40000000000100000000043000000000001000000000228000000000010000000001e400000000001000000000120000000000010000000000fc000000000010000000000a80000000000100000000009400000000001000000000068000000000010000000000600000000000100000000004800000000001000000000040000000000010000000000300000000000100000000002c00000000001000000000024000000000010000000000200000000000100000000001c000000000010000000000180000000000100000000001400000000001000000000024000000000020000000000100000000000100000000001c0000000000200000000000c0000000000100000000002c000000000040000000000140000000000200000000001c000000000030000000000080000000000100000000001c000000000040000000000140000000000300000000000c000000000020000000000100000000000300000000001800000000005000000000028000000000090000000000240000000000a0000000000140000000000600000000000c000000000040000000000080000000000300000000000c00000000005000000000010000000000070000000000040000000000200000000000c00000000007000000000008000000000050000000000100000000000b0000000000040000000000300000000000800000000007000000000004000000000040000000000080000000000900000000000400000000005000000000004000000000060000000000040000000000700000000000400000000008000000000004000000000090000000000040000000000b0000000000040000000000c0000000000040000000001000000000000400000000012000000000004000000000180000000000040000000001a000000000004000000000250000000000040000000002a0000000000040000000003f00000000000400000000048000000000004000000000790000000000040000000008a0000000000040000000010c00000000000400000000135000000000004000000002e40000000000040000000036800000000000400000000b4300000000000400000000da000000000000400000004dba000000000004000000061bf00000000000400000060e5800000000000400000081a3400000000000400004facec100000000000400007794913000000000005ffffafec49f000000000007ffff87e2739,
  dec 47 92 0xffffe97a7654000000000005ffffc3f139c8000000000010000166eb7d400000000000400003bca48980000000000100000015acee00000000000400000040d1a00000000000100000000f5c8000000000004000000030df8000000000010000000020f4000000000004000000006d0000000000001000000000806000000000004000000001b40000000000010000000002ca0000000000040000000009a80000000000100000000013a000000000004000000000450000000000010000000000a20000000000040000000002400000000000100000000005c0000000000040000000001500000000000100000000003a0000000000040000000000d0000000000010000000000260000000000040000000000900000000000100000000001c00000000000400000000006000000000001000000000014000000000004000000000048000000000010000000000100000000000040000000000380000000000100000000000c000000000004000000000028000000000010000000000120000000000080000000000200000000000100000000000e0000000000080000000000180000000000100000000001000000000000c0000000000280000000000200000000000e00000000000c0000000000100000000000100000000000e000000000010000000000028000000000030000000000060000000000080000000000200000000000300000000000c0000000000140000000000580000000000a00000000001400000000002c000000000028000000000060000000000060000000000100000000000100000000000300000000000600000000001400000000002000000000007000000000002000000000008000000000018000000000070000000000040000000000140000000000180000000000800000000000200000000000c00000000001000000000007000000000002000000000010000000000010000000000090000000000020000000000140000000000080000000000600000000000200000000001c000000000008000000000080000000000020000000000240000000000080000000000a0000000000020000000000300000000000080000000000e000000000002000000000048000000000008000000000130000000000020000000000680000000000080000000001d0000000000020000000000a80000000000080000000002e000000000002000000000120000000000008000000000510000000000020000000002280000000000080000000009d0000000000020000000004d400000000000800000000165000000000002000000000da0000000000008000000004030000000000020000000036800000000000080000000107a0000000000020000000186fc00000000000800000007ae40000000000020000002068d0000000000008000000ad67700000000000200001de5244c0000000000080000b375bea000000000002ffffe1f89ce400000000000fffff4bd3b2a,
  dec 48 94 0xffffef1bd91e0000000000017ffff4bd3b2a000000000001000010d4f1eb00000000000100000b375bea0000000000010000000e7e610000000000010000000ad677000000000001000000009a75000000000001000000007ae40000000000010000000013eb00000000000100000000107a0000000000010000000004b900000000000100000000040300000000000100000000019d0000000000010000000001650000000000010000000000b300000000000100000000009d00000000000100000000005b00000000000100000000005100000000000100000000003400000000000100000000002e00000000000100000000002000000000000100000000001d00000000000100000000001500000000000100000000001300000000000100000000000f00000000000100000000000e00000000000100000000000b00000000000100000000000a00000000000100000000000800000000000100000000000f00000000000200000000000600000000000100000000000b00000000000200000000000500000000000100000000000900000000000200000000000400000000000100000000000700000000000200000000000300000000000100000000000800000000000300000000000500000000000200000000000900000000000400000000000200000000000100000000000700000000000400000000000300000000000200000000000700000000000500000000000400000000000300000000000600000000000500000000000b00000000000a00000000000a00000000000b00000000000500000000000600000000000300000000000400000000000500000000000700000000000200000000000300000000000400000000000700000000000100000000000200000000000400000000000900000000000200000000000500000000000300000000000800000000000100000000000300000000000200000000000700000000000100000000000400000000000200000000000900000000000100000000000500000000000200000000000b00000000000100000000000600000000000200000000000f00000000000100000000000800000000000100000000000a00000000000100000000000b00000000000100000000000e00000000000100000000000f00000000000100000000001300000000000100000000001500000000000100000000001d00000000000100000000002000000000000100000000002e00000000000100000000003400000000000100000000005100000000000100000000005b00000000000100000000009d0000000000010000000000b300000000000100000000016500000000000100000000019d0000000000010000000004030000000000010000000004b900000000000100000000107a0000000000010000000013eb000000000001000000007ae4000000000001000000009a750000000000010000000ad6770000000000010000000e7e6100000000000100000b375bea000000000001000010d4f1eb0000000000017ffff4bd3b2a000000000001ffffef1bd91e,
  dec 49 96 0xfffff354e30b8000000000005ffffde37b23c00000000000100000ca0fa988000000000004000021a9e3d600000000000100000009b08780000000000040000001cfcc200000000000100000000610a00000000000040000000134ea000000000001000000000c0900000000000040000000027d60000000000010000000002c700000000000040000000009720000000000010000000000ee800000000000400000000033a000000000001000000000065800000000000400000000016600000000000100000000003300000000000040000000000b600000000000100000000001d0000000000004000000000068000000000001000000000012000000000000400000000004000000000000100000000000c000000000000400000000002a000000000001000000000008000000000000400000000001e00000000000100000000000600000000000040000000000160000000000010000000000048000000000004000000000010000000000001000000000003800000000000400000000000c000000000001000000000002800000000000400000000001c00000000000300000000000200000000000040000000000160000000000030000000000038000000000008000000000006000000000001000000000002800000000000800000000000e0000000000030000000000048000000000010000000000004000000000001000000000002800000000000c0000000000060000000000020000000000038000000000014000000000008000000000003000000000003000000000001400000000001600000000000a000000000005000000000002c00000000000a000000000006000000000001800000000001000000000000a000000000007000000000001000000000000c0000000000060000000000050000000000008000000000008000000000008000000000009000000000001800000000001c000000000004000000000005000000000000800000000000c000000000004000000000007000000000001800000000002c000000000002000000000004000000000001800000000003800000000000200000000000500000000000080000000000180000000000020000000000070000000000008000000000020000000000002000000000009000000000000800000000002c00000000000200000000000c000000000000800000000003c0000000000020000000000100000000000008000000000054000000000002000000000018000000000000800000000008000000000000200000000002400000000000080000000000d000000000000200000000003a000000000000800000000016c00000000000200000000006600000000000080000000002cc0000000000020000000000cb00000000000080000000006740000000000020000000001dd00000000000080000000012e400000000000200000000058e0000000000008000000004fac00000000000200000000181200000000000080000000269d400000000000200000000c214000000000000800000039f98400000000000200000013610f000000000000800004353c7ac00000000000200001941f531000000000000bffffbc6f6478000000000003ffffe6a9c617,
  dec 50 98 0xfffff67faa66c0000000000017ffff9aa7185c0000000000010000097994978000000000001000006507d4c4000000000001000000067a07c00000000000100000004d843c000000000001000000003cf3c0000000000010000000030850000000000001000000000745400000000000100000000060480000000000010000000001a24000000000001000000000163800000000000100000000008980000000000010000000000774000000000001000000000039c000000000001000000000032c00000000000100000000001cc0000000000010000000000198000000000001000000000010400000000000100000000000e800000000000100000000000a0000000000001000000000009000000000000100000000000680000000000010000000000060000000000001000000000004800000000000100000000000400000000000010000000000034000000000001000000000003000000000000100000000000280000000000010000000000024000000000001000000000001c00000000000100000000000340000000000020000000000018000000000001000000000001400000000000100000000000240000000000020000000000010000000000001000000000001c0000000000020000000000028000000000003000000000000c0000000000010000000000014000000000002000000000001c000000000003000000000002c00000000000500000000000080000000000010000000000014000000000003000000000000c000000000002000000000001c00000000000500000000000100000000000030000000000018000000000005000000000002c00000000000a000000000002800000000000b0000000000014000000000006000000000000c00000000000400000000000140000000000070000000000008000000000003000000000000c0000000000050000000000004000000000002000000000001400000000000b000000000000c00000000000700000000000080000000000050000000000004000000000003000000000000c00000000000a00000000000080000000000070000000000004000000000004000000000000800000000000900000000000040000000000050000000000004000000000006000000000000800000000000d00000000000040000000000070000000000004000000000009000000000000400000000000a000000000000400000000000c000000000000400000000000d000000000000400000000001000000000000040000000000120000000000004000000000018000000000000400000000001a00000000000040000000000240000000000004000000000028000000000000400000000003a00000000000040000000000410000000000004000000000066000000000000400000000007300000000000040000000000cb00000000000040000000000e700000000000040000000001dd0000000000004000000000226000000000000400000000058e000000000000400000000068900000000000040000000018120000000000004000000001d15000000000000400000000c214000000000000400000000f3cf000000000000400000013610f000000000000400000019e81f000000000000400001941f5310000000000004000025e6525e0000000000005ffffe6a9c6170000000000007ffffd9fea99b,
  dec 51 100 0xfffff8dfbfde00000000000005ffffecff54cd80000000000010000071bbfcc40000000000004000012f3292f0000000000001000000045412a00000000000040000000cf40f8000000000001000000002646c00000000000040000000079e7800000000000100000000046400000000000004000000000e8a80000000000010000000000f600000000000004000000000344800000000000100000000004f600000000000040000000001130000000000001000000000020e00000000000040000000000738000000000001000000000010200000000000040000000000398000000000001000000000009000000000000040000000000208000000000001000000000005800000000000040000000000140000000000001000000000003a000000000000400000000000d0000000000001000000000002800000000000040000000000090000000000001000000000001c00000000000040000000000068000000000001000000000001600000000000040000000000050000000000001000000000001000000000000040000000000038000000000001000000000000c00000000000040000000000058000000000002000000000000a00000000000040000000000048000000000002000000000000800000000000040000000000038000000000002000000000000600000000000040000000000058000000000004000000000000a00000000000080000000000038000000000003000000000000400000000000040000000000048000000000005000000000000a000000000000c00000000000180000000000020000000000008000000000000c0000000000028000000000004000000000000c0000000000014000000000006000000000000b0000000000016000000000003000000000000280000000000060000000000008000000000001400000000000180000000000040000000000004000000000000c0000000000018000000000005000000000000a000000000002400000000000080000000000020000000000006000000000001c00000000000100000000000050000000000008000000000002c00000000000080000000000030000000000004000000000001c00000000000080000000000040000000000004000000000002400000000000080000000000050000000000004000000000002c00000000000080000000000060000000000002000000000001c000000000000800000000000800000000000020000000000028000000000000800000000000b00000000000020000000000034000000000000800000000000e00000000000020000000000048000000000000800000000001400000000000020000000000068000000000000800000000001d000000000000200000000000a0000000000000800000000002c000000000000200000000001040000000000008000000000048000000000000200000000001cc00000000000080000000000810000000000002000000000039c000000000000800000000010700000000000020000000000898000000000000800000000027b00000000000020000000001a2400000000000080000000007b00000000000002000000000745400000000000080000000023200000000000002000000003cf3c00000000000080000000132360000000000002000000067a07c000000000000800000022a095000000000000200000979949780000000000008000038ddfe620000000000002fffff67faa66c000000000000fffffc6fdfef0,
  dec 52 102 0xfffffaa7cff0000000000000017ffffc6fdfef0000000000000100000555300a000000000000010000038ddfe62000000000000100000002e46ad0000000000001000000022a095000000000000100000000180800000000000001000000001323600000000000010000000002a69000000000000100000000023200000000000001000000000090a000000000000100000000007b0000000000000100000000002dc0000000000001000000000027b0000000000001000000000012b0000000000001000000000010700000000000010000000000091000000000000100000000000810000000000001000000000005000000000000010000000000048000000000000100000000000310000000000001000000000002c000000000000100000000000200000000000001000000000001d00000000000010000000000016000000000000100000000000140000000000001000000000000f0000000000001000000000000e0000000000001000000000000c0000000000001000000000000b000000000000100000000000090000000000001000000000000800000000000010000000000007000000000000100000000000060000000000001000000000000b00000000000020000000000005000000000000100000000000040000000000001000000000000f0000000000004000000000000700000000000020000000000003000000000000100000000000080000000000003000000000000500000000000020000000000007000000000000300000000000020000000000001000000000000900000000000050000000000005000000000000300000000000030000000000002000000000000400000000000030000000000005000000000000400000000000060000000000005000000000000c000000000000b000000000000b000000000000c0000000000005000000000000600000000000040000000000005000000000000300000000000040000000000002000000000000300000000000030000000000005000000000000500000000000090000000000001000000000000200000000000030000000000007000000000000200000000000050000000000003000000000000800000000000010000000000003000000000000200000000000070000000000004000000000000f00000000000010000000000004000000000000100000000000050000000000002000000000000b000000000000100000000000060000000000001000000000000700000000000010000000000008000000000000100000000000090000000000001000000000000b0000000000001000000000000c0000000000001000000000000e0000000000001000000000000f00000000000010000000000014000000000000100000000000160000000000001000000000001d000000000000100000000000200000000000001000000000002c0000000000001000000000003100000000000010000000000048000000000000100000000000500000000000001000000000008100000000000010000000000091000000000000100000000001070000000000001000000000012b0000000000001000000000027b000000000000100000000002dc000000000000100000000007b00000000000001000000000090a0000000000001000000000232000000000000010000000002a6900000000000010000000013236000000000000100000000180800000000000001000000022a095000000000000100000002e46ad00000000000010000038ddfe62000000000000100000555300a000000000000017ffffc6fdfef00000000000001fffffaa7cff00,
  dec 53 104 0xfffffbfddbf9580000000000005fffff54f9fe00000000000000100000400242108000000000000400000aaa60140000000000000100000001eead40000000000000400000005c8d5a0000000000001000000000f15a800000000000040000000030100000000000000100000000019990000000000000400000000054d20000000000001000000000054f800000000000040000000001214000000000000100000000001a60000000000000400000000005b8000000000000100000000000aa000000000000040000000000256000000000000100000000000518000000000000400000000001220000000000001000000000002c8000000000000400000000000a00000000000001000000000001b000000000000040000000000062000000000000100000000000118000000000000400000000000400000000000001000000000000c00000000000004000000000002c0000000000001000000000000880000000000004000000000001e0000000000001000000000000600000000000004000000000002e000000000000200000000000050000000000000400000000000120000000000001000000000000380000000000004000000000001a000000000000200000000000030000000000000400000000000200000000000003000000000000280000000000004000000000000800000000000010000000000003800000000000080000000000014000000000000300000000000018000000000000400000000000100000000000003000000000000280000000000008000000000001200000000000040000000000001000000000000040000000000012000000000000500000000000028000000000000c0000000000006000000000000200000000000020000000000000c000000000000a00000000000040000000000003000000000000140000000000018000000000000b000000000000580000000000030000000000000a00000000000060000000000002000000000000140000000000006000000000000400000000000010000000000000c00000000000060000000000005000000000000280000000000024000000000000200000000000020000000000002000000000000240000000000004000000000000500000000000018000000000002000000000000020000000000003000000000000180000000000028000000000000400000000000070000000000000800000000000100000000000002000000000000500000000000018000000000004000000000000020000000000006000000000000100000000000034000000000000200000000000070000000000000800000000000240000000000002000000000000a00000000000010000000000005c0000000000002000000000000c00000000000008000000000003c0000000000002000000000001100000000000008000000000005800000000000020000000000018000000000000080000000000080000000000000200000000000230000000000000800000000000c40000000000002000000000003600000000000008000000000014000000000000020000000000059000000000000080000000000244000000000000200000000000a30000000000000800000000004ac00000000000020000000000154000000000000080000000000b700000000000002000000000034c00000000000008000000000242800000000000020000000000a9f00000000000008000000000a9a4000000000000200000000033320000000000000800000000602000000000000002000000001e2b5000000000000080000000b91ab4000000000000200000003dd5a80000000000000800001554c0280000000000000200000800484210000000000000bffffea9f3fc000000000000003fffff7fbb7f2b,
  dec 54 106 0xfffffcfe64fe0400000000000017ffffdfeedfcac00000000000010000030045d0480000000000001000002001210840000000000001000000014a7388000000000000100000000f756a0000000000000100000000097784000000000000100000000078ad400000000000010000000000f72400000000000010000000000ccc80000000000001000000000031ec000000000000100000000002a7c000000000000100000000000f30000000000000100000000000d300000000000001000000000006080000000000001000000000005500000000000001000000000002e000000000000010000000000028c00000000000010000000000018c0000000000001000000000001640000000000001000000000000ec0000000000001000000000000d800000000000010000000000009800000000000010000000000008c00000000000010000000000006800000000000010000000000006000000000000010000000000004800000000000010000000000004400000000000010000000000003800000000000010000000000003000000000000010000000000002800000000000010000000000004c00000000000020000000000002000000000000010000000000001c00000000000010000000000001800000000000010000000000002c00000000000020000000000001400000000000010000000000002400000000000020000000000001000000000000010000000000001c00000000000020000000000002800000000000030000000000000c00000000000010000000000002000000000000030000000000001400000000000020000000000002400000000000040000000000000800000000000010000000000001c00000000000040000000000001400000000000030000000000000c00000000000020000000000001000000000000030000000000001400000000000040000000000001c000000000000600000000000030000000000000b0000000000002c000000000000c0000000000001800000000000070000000000001000000000000050000000000000c00000000000040000000000000800000000000030000000000000c00000000000050000000000001000000000000070000000000000400000000000020000000000001000000000000090000000000000800000000000050000000000000c00000000000080000000000000400000000000030000000000000c000000000000a00000000000008000000000000700000000000004000000000000400000000000008000000000000900000000000004000000000000500000000000008000000000000b00000000000004000000000000600000000000004000000000000700000000000004000000000000800000000000008000000000001300000000000004000000000000a00000000000004000000000000c00000000000004000000000000e00000000000004000000000001100000000000004000000000001200000000000004000000000001800000000000004000000000001a00000000000004000000000002300000000000004000000000002600000000000004000000000003600000000000004000000000003b0000000000000400000000000590000000000000400000000000630000000000000400000000000a30000000000000400000000000b800000000000004000000000015400000000000004000000000018200000000000004000000000034c0000000000000400000000003cc000000000000040000000000a9f000000000000040000000000c7b000000000000040000000003332000000000000040000000003dc900000000000004000000001e2b5000000000000040000000025de10000000000000400000003dd5a8000000000000040000000529ce20000000000000400000800484210000000000000400000c011741200000000000005fffff7fbb7f2b00000000000007fffff3f993f81,
  dec 55 108 0xfffffdbecbc03600000000000005fffff9fcc9fc0800000000000010000024050d40e00000000000004000006008ba090000000000000100000000dcb7da000000000000040000000294e71000000000000010000000005f0ae000000000000040000000012ef0800000000000010000000000951a000000000000040000000001ee48000000000000100000000001d5200000000000004000000000063d80000000000001000000000008c00000000000000400000000001e6000000000000010000000000036c0000000000000400000000000c1000000000000010000000000019c00000000000004000000000005c00000000000001000000000000de000000000000040000000000031800000000000010000000000008400000000000004000000000001d8000000000000100000000000054000000000000040000000000013000000000000010000000000003800000000000004000000000000d0000000000000100000000000028000000000000040000000000009000000000000010000000000001e00000000000004000000000000700000000000001000000000000160000000000000400000000000050000000000000100000000000012000000000000040000000000004000000000000010000000000000e00000000000004000000000000300000000000001000000000000160000000000000800000000000028000000000000100000000000012000000000000080000000000002000000000000010000000000000e0000000000000800000000000068000000000000400000000000006000000000000040000000000004000000000000030000000000000a0000000000000800000000000058000000000000500000000000004000000000000040000000000003800000000000040000000000000a0000000000000c000000000000180000000000002000000000000080000000000000c0000000000002800000000000040000000000000e0000000000001800000000000060000000000000b00000000000016000000000000300000000000003000000000000070000000000000800000000000014000000000000180000000000004000000000000040000000000000c000000000000180000000000005000000000000080000000000001c0000000000000800000000000020000000000000a0000000000002c000000000000100000000000005000000000000060000000000002000000000000008000000000000300000000000008000000000000340000000000001000000000000070000000000000200000000000010000000000000100000000000009000000000000020000000000001400000000000010000000000000b00000000000002000000000000180000000000000800000000000070000000000000200000000000020000000000000080000000000009000000000000020000000000002800000000000008000000000000b000000000000020000000000003800000000000008000000000000f0000000000000200000000000048000000000000080000000000014000000000000020000000000006800000000000008000000000001c000000000000020000000000009800000000000008000000000002a00000000000002000000000000ec000000000000080000000000042000000000000020000000000018c00000000000008000000000006f00000000000002000000000002e00000000000000800000000000ce00000000000002000000000006080000000000000800000000001b60000000000000200000000000f3000000000000008000000000046000000000000002000000000031ec000000000000080000000000ea9000000000000020000000000f724000000000000080000000004a8d000000000000020000000009778400000000000008000000002f85700000000000002000000014a73880000000000000800000006e5bed000000000000020000030045d048000000000000080000120286a0700000000000002fffffcfe64fe040000000000000fffffedf65e01b,
  dec 56 110 0xfffffe4f18d11c000000000000017ffffedf65e01b00000000000001000001b04f981a0000000000000100000120286a07000000000000010000000093681b00000000000001000000006e5bed000000000000010000000003ba05000000000000010000000002f85700000000000001000000000059ef0000000000000100000000004a8d00000000000001000000000011370000000000000100000000000ea9000000000000010000000000050a000000000000010000000000046000000000000001000000000001f100000000000001000000000001b600000000000001000000000000e700000000000001000000000000ce000000000000010000000000007b000000000000010000000000006f00000000000001000000000000480000000000000100000000000042000000000000010000000000002e000000000000010000000000002a000000000000010000000000001f000000000000010000000000001c000000000000010000000000001600000000000001000000000000140000000000000100000000000010000000000000010000000000000f000000000000010000000000000c000000000000010000000000000b000000000000010000000000000900000000000001000000000000110000000000000200000000000007000000000000010000000000000d000000000000020000000000000600000000000001000000000000100000000000000300000000000005000000000000010000000000000d000000000000030000000000000400000000000001000000000000070000000000000200000000000003000000000000010000000000000b00000000000004000000000000050000000000000200000000000007000000000000030000000000000b0000000000000500000000000002000000000000010000000000000700000000000004000000000000050000000000000300000000000003000000000000020000000000000400000000000003000000000000050000000000000400000000000007000000000000060000000000000c0000000000000b0000000000000b0000000000000c0000000000000600000000000007000000000000040000000000000500000000000003000000000000040000000000000200000000000003000000000000030000000000000500000000000004000000000000070000000000000100000000000002000000000000050000000000000b00000000000003000000000000070000000000000200000000000005000000000000040000000000000b000000000000010000000000000300000000000002000000000000070000000000000100000000000004000000000000030000000000000d000000000000010000000000000500000000000003000000000000100000000000000100000000000006000000000000020000000000000d000000000000010000000000000700000000000002000000000000110000000000000100000000000009000000000000010000000000000b000000000000010000000000000c000000000000010000000000000f000000000000010000000000001000000000000001000000000000140000000000000100000000000016000000000000010000000000001c000000000000010000000000001f000000000000010000000000002a000000000000010000000000002e00000000000001000000000000420000000000000100000000000048000000000000010000000000006f000000000000010000000000007b00000000000001000000000000ce00000000000001000000000000e700000000000001000000000001b600000000000001000000000001f10000000000000100000000000460000000000000010000000000050a0000000000000100000000000ea900000000000001000000000011370000000000000100000000004a8d00000000000001000000000059ef000000000000010000000002f857000000000000010000000003ba0500000000000001000000006e5bed000000000000010000000093681b0000000000000100000120286a0700000000000001000001b04f981a000000000000017ffffedf65e01b00000000000001fffffe4f18d11c,
  dec 57 112 0xfffffebb529d5e000000000000005fffffc9e31a2380000000000000100000144485739000000000000004000003609f30340000000000000100000000626f410000000000000040000000126d036000000000000010000000002566b0000000000000040000000007740a000000000000010000000000363c0000000000000040000000000b3de0000000000000100000000000a1b0000000000000040000000000226e00000000000001000000000002e680000000000000400000000000a14000000000000010000000000011a000000000000004000000000003e20000000000000100000000000081800000000000004000000000001ce0000000000000100000000000044800000000000004000000000000f600000000000001000000000000280000000000000040000000000009000000000000001000000000000190000000000000040000000000005c00000000000001000000000000110000000000000040000000000003e000000000000010000000000000c0000000000000040000000000002c00000000000001000000000000088000000000000040000000000002000000000000001000000000000068000000000000040000000000001800000000000001000000000000050000000000000040000000000001200000000000001000000000000040000000000000040000000000000e000000000000010000000000000300000000000000400000000000016000000000000020000000000000280000000000000400000000000012000000000000020000000000000200000000000000400000000000016000000000000030000000000000380000000000000800000000000006000000000000010000000000000400000000000000c0000000000000a000000000000020000000000000380000000000000c0000000000001a00000000000006000000000000010000000000000040000000000000e000000000000040000000000000280000000000000c00000000000006000000000000020000000000000200000000000000c0000000000000a00000000000004000000000000038000000000000180000000000001a0000000000000c000000000000060000000000000340000000000000c000000000000070000000000000200000000000001400000000000006000000000000040000000000000100000000000000c00000000000006000000000000050000000000000200000000000001c00000000000002000000000000020000000000000300000000000003400000000000006000000000000070000000000000100000000000001400000000000006000000000000080000000000000080000000000000c00000000000004000000000000070000000000000180000000000002c00000000000002000000000000040000000000000100000000000002400000000000002000000000000050000000000000100000000000002c00000000000002000000000000060000000000000080000000000001c000000000000020000000000000800000000000000800000000000024000000000000020000000000000a00000000000000800000000000030000000000000020000000000000d0000000000000080000000000004000000000000002000000000000110000000000000080000000000005800000000000002000000000000180000000000000080000000000007c0000000000000200000000000022000000000000008000000000000b80000000000000200000000000032000000000000008000000000001200000000000000200000000000050000000000000008000000000001ec00000000000002000000000000890000000000000080000000000039c0000000000000200000000000103000000000000008000000000007c400000000000002000000000002340000000000000080000000000142800000000000002000000000005cd000000000000008000000000044dc0000000000000200000000001436000000000000008000000000167bc0000000000000200000000006c78000000000000008000000000ee814000000000000020000000004acd6000000000000008000000024da06c0000000000000200000000c4de82000000000000008000006c13e6068000000000000020000028890ae7200000000000000bfffff93c63447000000000000003fffffd76a53abc,
  dec 58 114 0xffffff0c7df6538000000000000017fffff5da94eaf000000000000001000000f33eaefa800000000000001000000a2242b9c8000000000000010000000041b9b2000000000000001000000003137a08000000000000010000000001774e00000000000000100000000012b35800000000000001000000000020b300000000000000100000000001b1e000000000000001000000000005ee4000000000000010000000000050d800000000000001000000000001ab80000000000000100000000000173400000000000001000000000000a00000000000000010000000000008d00000000000000100000000000048c0000000000000100000000000040c00000000000001000000000000260000000000000010000000000002240000000000000100000000000016000000000000001000000000000140000000000000010000000000000dc000000000000010000000000000c8000000000000010000000000000940000000000000100000000000008800000000000001000000000000068000000000000010000000000000600000000000000100000000000004c0000000000000100000000000004400000000000001000000000000038000000000000010000000000000340000000000000100000000000002c0000000000000100000000000002800000000000001000000000000024000000000000010000000000000200000000000000100000000000001c000000000000010000000000000180000000000000100000000000002c0000000000000200000000000001400000000000001000000000000024000000000000020000000000000100000000000000100000000000001c000000000000020000000000000280000000000000300000000000000c00000000000001000000000000020000000000000030000000000000140000000000000200000000000001c000000000000030000000000000080000000000000100000000000002c00000000000006000000000000014000000000000030000000000000200000000000000500000000000000c00000000000002000000000000010000000000000030000000000000140000000000000400000000000001c000000000000060000000000000340000000000000c0000000000000300000000000000d000000000000018000000000000070000000000000100000000000000500000000000000c00000000000004000000000000008000000000000030000000000000140000000000000800000000000000c000000000000050000000000000180000000000000b0000000000000040000000000000200000000000000c000000000000070000000000000080000000000000500000000000000c000000000000080000000000000040000000000000300000000000000c0000000000000a000000000000008000000000000070000000000000040000000000000400000000000000800000000000009000000000000004000000000000050000000000000080000000000000b000000000000004000000000000060000000000000040000000000000700000000000000400000000000008000000000000004000000000000090000000000000040000000000000a0000000000000040000000000000b0000000000000040000000000000d0000000000000040000000000000e0000000000000040000000000001100000000000000400000000000013000000000000004000000000000180000000000000040000000000001a000000000000004000000000000220000000000000040000000000002500000000000000400000000000032000000000000004000000000000370000000000000040000000000005000000000000000400000000000058000000000000004000000000000890000000000000040000000000009800000000000000400000000000103000000000000004000000000001230000000000000040000000000023400000000000000400000000000280000000000000004000000000005cd000000000000004000000000006ae00000000000000400000000001436000000000000004000000000017b900000000000000400000000006c78000000000000004000000000082cc0000000000000040000000004acd60000000000000040000000005dd3800000000000000400000000c4de820000000000000040000000106e6c80000000000000040000028890ae72000000000000004000003ccfabbea000000000000005fffffd76a53abc000000000000007fffffc31f7d94e,
  dec 59 116 0xffffff495e78ea0000000000000005fffffe18fbeca7000000000000001000000b674a14a0000000000000004000001e67d5df5000000000000001000000002be1860000000000000004000000008373640000000000000010000000000eb5780000000000000040000000002ee9c000000000000001000000000013b64000000000000004000000000041660000000000000010000000000037ae00000000000000400000000000bdc800000000000001000000000000f60000000000000004000000000003570000000000000010000000000005ac0000000000000040000000000014000000000000000100000000000028c000000000000004000000000000918000000000000010000000000001520000000000000040000000000004c0000000000000010000000000000c20000000000000040000000000002c0000000000000010000000000000780000000000000040000000000001b800000000000001000000000000050000000000000004000000000000128000000000000010000000000000380000000000000040000000000000d0000000000000010000000000000280000000000000040000000000000980000000000000100000000000001e00000000000000400000000000007000000000000001000000000000018000000000000004000000000000058000000000000010000000000000120000000000000040000000000000880000000000000200000000000000e0000000000000040000000000000680000000000000200000000000000c0000000000000040000000000000580000000000000200000000000000a000000000000004000000000000068000000000000030000000000000080000000000000040000000000000380000000000000200000000000001400000000000000c0000000000000180000000000000100000000000001000000000000000c0000000000000280000000000000200000000000000e00000000000000c00000000000001000000000000001000000000000012000000000000014000000000000028000000000000030000000000000100000000000000140000000000000180000000000000200000000000000800000000000000c0000000000000280000000000000400000000000000e0000000000000180000000000000680000000000000c000000000000018000000000000034000000000000030000000000000070000000000000080000000000000140000000000000180000000000000400000000000000400000000000000c0000000000000280000000000000800000000000000600000000000001400000000000002800000000000009000000000000002000000000000008000000000000018000000000000070000000000000040000000000000140000000000000180000000000000800000000000000200000000000000c0000000000000180000000000000a00000000000000400000000000001c000000000000008000000000000040000000000000060000000000000340000000000000080000000000000500000000000000400000000000002c00000000000000800000000000006000000000000004000000000000034000000000000008000000000000070000000000000040000000000000440000000000000080000000000000900000000000000200000000000002c0000000000000080000000000000c0000000000000020000000000000380000000000000080000000000000f00000000000000200000000000004c000000000000008000000000000140000000000000020000000000000680000000000000080000000000001c000000000000002000000000000094000000000000008000000000000280000000000000020000000000000dc0000000000000080000000000003c00000000000000200000000000016000000000000000800000000000061000000000000002000000000000260000000000000008000000000000a900000000000000200000000000048c00000000000000800000000000146000000000000002000000000000a00000000000000008000000000002d6000000000000002000000000001ab8000000000000008000000000007b0000000000000002000000000005ee400000000000000800000000001bd7000000000000002000000000020b3000000000000000800000000009db20000000000000020000000001774e000000000000000800000000075abc0000000000000020000000041b9b20000000000000008000000015f0c30000000000000002000000f33eaefa8000000000000008000005b3a50a50000000000000002ffffff0c7df653800000000000000ffffffa4af3c750,
  dec 60 118 0xffffff7706dac800000000000000017fffffa4af3c75000000000000000100000088db377ad0000000000000010000005b3a50a50000000000000001000000001d4b4650000000000000010000000015f0c300000000000000010000000000938e1000000000000001000000000075abc00000000000000100000000000be18000000000000001000000000009db20000000000000010000000000020aa000000000000001000000000001bd70000000000000010000000000008d80000000000000010000000000007b00000000000000010000000000003370000000000000010000000000002d600000000000000100000000000016e0000000000000010000000000001460000000000000010000000000000bc0000000000000010000000000000a900000000000000100000000000006b00000000000000100000000000006100000000000000100000000000004200000000000000100000000000003c00000000000000100000000000002c00000000000000100000000000002800000000000000100000000000001e00000000000000100000000000001c00000000000000100000000000001600000000000000100000000000001400000000000000100000000000001000000000000000100000000000000f00000000000000100000000000000d00000000000000100000000000000c00000000000000100000000000000a00000000000000100000000000000900000000000000100000000000000800000000000000100000000000000700000000000000100000000000000600000000000000100000000000001100000000000000300000000000000500000000000000100000000000000900000000000000200000000000000400000000000000100000000000000f00000000000000400000000000000700000000000000200000000000000d00000000000000400000000000000300000000000000100000000000000800000000000000300000000000000500000000000000200000000000000900000000000000400000000000000200000000000000100000000000000900000000000000500000000000000500000000000000300000000000000800000000000000500000000000000300000000000000200000000000000400000000000000300000000000000500000000000000400000000000000700000000000000600000000000000d00000000000000c00000000000000c00000000000000d00000000000000600000000000000700000000000000400000000000000500000000000000300000000000000400000000000000200000000000000300000000000000500000000000000800000000000000300000000000000500000000000000500000000000000900000000000000100000000000000200000000000000400000000000000900000000000000200000000000000500000000000000300000000000000800000000000000100000000000000300000000000000400000000000000d00000000000000200000000000000700000000000000400000000000000f00000000000000100000000000000400000000000000200000000000000900000000000000100000000000000500000000000000300000000000001100000000000000100000000000000600000000000000100000000000000700000000000000100000000000000800000000000000100000000000000900000000000000100000000000000a00000000000000100000000000000c00000000000000100000000000000d00000000000000100000000000000f00000000000000100000000000001000000000000000100000000000001400000000000000100000000000001600000000000000100000000000001c00000000000000100000000000001e00000000000000100000000000002800000000000000100000000000002c00000000000000100000000000003c00000000000000100000000000004200000000000000100000000000006100000000000000100000000000006b0000000000000010000000000000a90000000000000010000000000000bc00000000000000100000000000014600000000000000100000000000016e0000000000000010000000000002d60000000000000010000000000003370000000000000010000000000007b00000000000000010000000000008d8000000000000001000000000001bd70000000000000010000000000020aa000000000000001000000000009db200000000000000100000000000be18000000000000001000000000075abc0000000000000010000000000938e10000000000000010000000015f0c30000000000000001000000001d4b4650000000000000010000005b3a50a5000000000000000100000088db377ad0000000000000017fffffa4af3c750000000000000001ffffff7706dac7f,
  dec 61 120 0xffffff99452423b8000000000000005fffffeee0db590000000000000000100000066a6e8812000000000000000400000111b66ef5a00000000000000100000000138defd8000000000000004000000003a968ca00000000000000100000000005c80780000000000000040000000001271c200000000000000100000000000728e0000000000000004000000000017c30000000000000001000000000001328800000000000000400000000000415400000000000000100000000000051680000000000000040000000000011b00000000000000010000000000001d2800000000000000400000000000066e0000000000000010000000000000cd00000000000000040000000000002dc000000000000001000000000000068000000000000000400000000000017800000000000000100000000000003b00000000000000040000000000000d600000000000000100000000000002480000000000000040000000000000840000000000000010000000000000180000000000000004000000000000058000000000000001000000000000010800000000000000400000000000003c00000000000000100000000000000c000000000000000400000000000002c000000000000001000000000000009000000000000000400000000000002000000000000000100000000000000680000000000000040000000000000320000000000000020000000000000058000000000000004000000000000014000000000000001000000000000004000000000000000400000000000001e000000000000002000000000000003800000000000000400000000000000c000000000000001000000000000005800000000000000800000000000000a0000000000000010000000000000048000000000000008000000000000008000000000000001000000000000005800000000000000c00000000000000e0000000000000020000000000000018000000000000004000000000000016000000000000004000000000000002800000000000000800000000000000e0000000000000030000000000000048000000000000010000000000000004000000000000001000000000000004800000000000001400000000000000a000000000000003000000000000001800000000000000800000000000000e000000000000005000000000000002000000000000000c00000000000000a000000000000004000000000000003800000000000001800000000000001c00000000000000d000000000000006800000000000003800000000000000c0000000000000070000000000000020000000000000014000000000000006000000000000004000000000000002800000000000001c000000000000004000000000000003000000000000001800000000000001400000000000000a0000000000000090000000000000008000000000000008000000000000008000000000000009000000000000001800000000000001c000000000000004000000000000005000000000000002000000000000002c000000000000002000000000000003000000000000001000000000000001c00000000000000600000000000000b0000000000000008000000000000010000000000000004000000000000009000000000000000800000000000001400000000000000400000000000000b0000000000000008000000000000018000000000000002000000000000007000000000000001000000000000003c000000000000002000000000000008000000000000000800000000000002800000000000000200000000000000b000000000000001000000000000006400000000000000200000000000000d00000000000000080000000000000400000000000000020000000000000120000000000000008000000000000058000000000000002000000000000018000000000000000800000000000007800000000000000200000000000002100000000000000080000000000000b0000000000000002000000000000030000000000000000800000000000010800000000000000200000000000004900000000000000080000000000001ac00000000000000200000000000007600000000000000080000000000002f00000000000000020000000000000d000000000000000080000000000005b800000000000000200000000000019a0000000000000008000000000000cdc0000000000000020000000000003a50000000000000008000000000002360000000000000002000000000000a2d00000000000000080000000000082a8000000000000002000000000002651000000000000000800000000002f86000000000000000200000000000e51c000000000000000800000000024e3840000000000000020000000000b900f000000000000000800000000752d19400000000000000200000000271bdfb0000000000000008000002236cddeb4000000000000002000000cd4dd1024000000000000000bfffffddc1b6b1fc000000000000003ffffff328a48476,
  dec 62 122 0xffffffb2f3db22880000000000000017fffffcca29211dc0000000000000010000004cfed83d780000000000000010000003353744090000000000000001000000000d0d4f1c0000000000000010000000009c6f7ec000000000000001000000000039fb5800000000000000100000000002e403c00000000000000100000000000450580000000000000010000000000039470000000000000001000000000000b3c400000000000000100000000000099440000000000000010000000000002ecc00000000000000100000000000028b400000000000000100000000000010840000000000000010000000000000e94000000000000001000000000000072c0000000000000010000000000000668000000000000001000000000000039c0000000000000010000000000000340000000000000001000000000000020800000000000000100000000000001d80000000000000010000000000000140000000000000001000000000000012400000000000000100000000000000d000000000000000100000000000000c00000000000000010000000000000090000000000000001000000000000008400000000000000100000000000000680000000000000010000000000000060000000000000001000000000000004c000000000000001000000000000004800000000000000100000000000000380000000000000010000000000000034000000000000001000000000000002c000000000000001000000000000005400000000000000200000000000000240000000000000010000000000000020000000000000001000000000000001c00000000000000100000000000000340000000000000020000000000000018000000000000001000000000000002c000000000000002000000000000001400000000000000100000000000000240000000000000020000000000000010000000000000001000000000000002c000000000000003000000000000001c000000000000002000000000000000c00000000000000100000000000000200000000000000030000000000000014000000000000002000000000000001c000000000000003000000000000002c000000000000005000000000000000800000000000000100000000000000240000000000000050000000000000014000000000000003000000000000000c000000000000002000000000000001c00000000000000500000000000000100000000000000030000000000000014000000000000004000000000000001c000000000000006000000000000003800000000000000d000000000000003400000000000000e00000000000000180000000000000070000000000000010000000000000005000000000000000c00000000000000400000000000000140000000000000070000000000000008000000000000003000000000000000c00000000000000500000000000000140000000000000090000000000000004000000000000002000000000000001400000000000000b000000000000000c0000000000000070000000000000008000000000000005000000000000000c00000000000000800000000000000040000000000000030000000000000008000000000000007000000000000000c00000000000000b000000000000000400000000000000400000000000000080000000000000090000000000000004000000000000005000000000000000800000000000000b0000000000000004000000000000006000000000000000800000000000000d0000000000000004000000000000007000000000000000400000000000000800000000000000040000000000000090000000000000008000000000000015000000000000000400000000000000b000000000000000400000000000000d000000000000000400000000000000e000000000000000400000000000001200000000000000040000000000000130000000000000004000000000000018000000000000000400000000000001a0000000000000004000000000000021000000000000000400000000000002400000000000000040000000000000300000000000000004000000000000034000000000000000400000000000004900000000000000040000000000000500000000000000004000000000000076000000000000000400000000000008200000000000000040000000000000d000000000000000040000000000000e7000000000000000400000000000019a00000000000000040000000000001cb00000000000000040000000000003a500000000000000040000000000004210000000000000004000000000000a2d0000000000000004000000000000bb300000000000000040000000000026510000000000000004000000000002cf1000000000000000400000000000e51c000000000000000400000000001141600000000000000040000000000b900f00000000000000040000000000e7ed6000000000000000400000000271bdfb00000000000000040000000034353c70000000000000004000000cd4dd1024000000000000000400000133fb60f5e0000000000000005ffffff328a484760000000000000007fffffecbcf6c89f,
  dec 63 124 0xffffffc636e45e3e0000000000000005ffffff65e7b6451000000000000000100000039c03e0c26000000000000000400000099fdb07af00000000000000010000000008b60db80000000000000004000000001a1a9e3800000000000000100000000002456f40000000000000004000000000073f6b0000000000000001000000000002994c0000000000000004000000000008a0b00000000000000010000000000006966000000000000000400000000000167880000000000000010000000000001ae800000000000000040000000000005d98000000000000001000000000000095a00000000000000040000000000002108000000000000001000000000000040400000000000000040000000000000e58000000000000001000000000000020200000000000000040000000000000738000000000000001000000000000011e0000000000000004000000000000041000000000000000100000000000000ae000000000000000400000000000002800000000000000010000000000000072000000000000000400000000000001a0000000000000001000000000000004e000000000000000400000000000001200000000000000010000000000000038000000000000000400000000000000d0000000000000001000000000000002800000000000000040000000000000098000000000000001000000000000002000000000000000040000000000000070000000000000001000000000000001800000000000000040000000000000058000000000000001000000000000001400000000000000040000000000000048000000000000001000000000000001000000000000000040000000000000038000000000000001000000000000000c00000000000000040000000000000088000000000000003000000000000000a00000000000000040000000000000070000000000000003000000000000001200000000000000080000000000000020000000000000001000000000000000e00000000000000080000000000000050000000000000003000000000000000600000000000000040000000000000040000000000000003000000000000000a00000000000000080000000000000038000000000000003000000000000001600000000000000140000000000000010000000000000001000000000000000e000000000000001000000000000000280000000000000030000000000000006000000000000000800000000000000380000000000000050000000000000008000000000000000c0000000000000028000000000000004000000000000000e0000000000000018000000000000007000000000000000d000000000000001a00000000000000380000000000000030000000000000007000000000000000800000000000000140000000000000018000000000000004000000000000000a000000000000001c000000000000001000000000000000300000000000000060000000000000014000000000000002000000000000000700000000000000020000000000000008000000000000002800000000000000b0000000000000006000000000000001c00000000000000100000000000000050000000000000006000000000000002000000000000000080000000000000030000000000000006000000000000002800000000000000100000000000000070000000000000002000000000000001000000000000000100000000000000090000000000000006000000000000003800000000000000080000000000000050000000000000006000000000000004400000000000000080000000000000060000000000000002000000000000001c000000000000000800000000000000800000000000000020000000000000024000000000000000800000000000000a0000000000000002000000000000002c000000000000000800000000000000c0000000000000002000000000000003800000000000000080000000000000100000000000000002000000000000004c000000000000000800000000000001400000000000000020000000000000068000000000000000800000000000001c000000000000000200000000000000900000000000000008000000000000027000000000000000200000000000000d0000000000000000800000000000003900000000000000020000000000000140000000000000000800000000000005700000000000000020000000000000208000000000000000800000000000008f0000000000000002000000000000039c00000000000000080000000000001010000000000000002000000000000072c00000000000000080000000000002020000000000000002000000000000108400000000000000080000000000004ad00000000000000020000000000002ecc0000000000000008000000000000d740000000000000002000000000000b3c400000000000000080000000000034b3000000000000000200000000000450580000000000000008000000000014ca60000000000000002000000000039fb580000000000000008000000000122b7a0000000000000002000000000d0d4f1c00000000000000080000000045b06dc00000000000000020000004cfed83d780000000000000008000001ce01f06130000000000000002ffffffb2f3db227c000000000000000ffffffe31b722f1b,
  dec 64 126 0xffffffd4a92b491c00000000000000017fffffe31b722f1f00000000000000010000002b50ebc1a100000000000000010000001ce01f061300000000000000010000000005d04693000000000000000100000000045b06dc0000000000000001000000000016c5e300000000000000010000000000122b7a000000000000000100000000000190be00000000000000010000000000014ca600000000000000010000000000003dc9000000000000000100000000000034b300000000000000010000000000000f7700000000000000010000000000000d740000000000000001000000000000054c000000000000000100000000000004ad00000000000000010000000000000240000000000000000100000000000002020000000000000001000000000000011d000000000000000100000000000001010000000000000001000000000000009e0000000000000001000000000000008f0000000000000001000000000000005f000000000000000100000000000000570000000000000001000000000000003e000000000000000100000000000000390000000000000001000000000000002a000000000000000100000000000000270000000000000001000000000000001e0000000000000001000000000000001c000000000000000100000000000000160000000000000001000000000000001400000000000000010000000000000011000000000000000100000000000000100000000000000001000000000000000d0000000000000001000000000000000c0000000000000001000000000000000a00000000000000010000000000000013000000000000000200000000000000080000000000000001000000000000000f00000000000000020000000000000007000000000000000100000000000000060000000000000001000000000000000b00000000000000020000000000000005000000000000000100000000000000090000000000000002000000000000001100000000000000040000000000000004000000000000000100000000000000070000000000000002000000000000000a000000000000000300000000000000030000000000000001000000000000000800000000000000030000000000000005000000000000000200000000000000070000000000000003000000000000000d00000000000000060000000000000002000000000000000100000000000000070000000000000004000000000000000500000000000000030000000000000003000000000000000200000000000000070000000000000005000000000000000400000000000000030000000000000005000000000000000400000000000000080000000000000007000000000000000e000000000000000d000000000000000d000000000000000e00000000000000070000000000000008000000000000000400000000000000050000000000000003000000000000000400000000000000050000000000000007000000000000000200000000000000030000000000000003000000000000000500000000000000040000000000000007000000000000000100000000000000020000000000000006000000000000000d000000000000000300000000000000070000000000000002000000000000000500000000000000030000000000000008000000000000000100000000000000030000000000000003000000000000000a00000000000000020000000000000007000000000000000100000000000000040000000000000004000000000000001100000000000000020000000000000009000000000000000100000000000000050000000000000002000000000000000b00000000000000010000000000000006000000000000000100000000000000070000000000000002000000000000000f00000000000000010000000000000008000000000000000200000000000000130000000000000001000000000000000a0000000000000001000000000000000c0000000000000001000000000000000d000000000000000100000000000000100000000000000001000000000000001100000000000000010000000000000014000000000000000100000000000000160000000000000001000000000000001c0000000000000001000000000000001e000000000000000100000000000000270000000000000001000000000000002a000000000000000100000000000000390000000000000001000000000000003e000000000000000100000000000000570000000000000001000000000000005f0000000000000001000000000000008f0000000000000001000000000000009e000000000000000100000000000001010000000000000001000000000000011d0000000000000001000000000000020200000000000000010000000000000240000000000000000100000000000004ad0000000000000001000000000000054c00000000000000010000000000000d7400000000000000010000000000000f77000000000000000100000000000034b300000000000000010000000000003dc900000000000000010000000000014ca6000000000000000100000000000190be00000000000000010000000000122b7a0000000000000001000000000016c5e3000000000000000100000000045b06dc00000000000000010000000005d0469300000000000000010000001ce01f061300000000000000010000002b50ebc1a100000000000000017fffffe31b722f1b0000000000000001ffffffd4a92b491b,
  dec 65 128 0xffffffdf7ee0784b80000000000000005ffffffa9525692380000000000000001000000207d2ef3368000000000000000400000056a1d7834200000000000000010000000003e12b1280000000000000004000000000ba08d26000000000000000100000000000e45040000000000000000400000000002d8bc60000000000000001000000000000f15a80000000000000004000000000003217c00000000000000010000000000002437000000000000000040000000000007b92000000000000000100000000000008e3800000000000000040000000000001eee00000000000000010000000000000300000000000000000040000000000000a98000000000000000100000000000001420000000000000000400000000000004800000000000000001000000000000009e00000000000000004000000000000023a0000000000000001000000000000005700000000000000004000000000000013c000000000000000100000000000000340000000000000000400000000000000be0000000000000001000000000000002180000000000000004000000000000007c000000000000000100000000000000168000000000000000400000000000000540000000000000001000000000000001000000000000000004000000000000003c0000000000000001000000000000000c00000000000000004000000000000002c000000000000000100000000000000090000000000000000400000000000000220000000000000001000000000000000700000000000000004000000000000001a00000000000000010000000000000005800000000000000040000000000000014000000000000000100000000000000048000000000000000400000000000000100000000000000001000000000000000380000000000000004000000000000001a0000000000000002000000000000000300000000000000004000000000000001600000000000000020000000000000002800000000000000040000000000000012000000000000000200000000000000020000000000000000400000000000000160000000000000003000000000000000380000000000000008000000000000002000000000000000050000000000000001800000000000000040000000000000010000000000000000300000000000000028000000000000000800000000000000120000000000000004000000000000000100000000000000004000000000000001a0000000000000007000000000000000380000000000000010000000000000000a0000000000000003000000000000000180000000000000008000000000000000e000000000000000500000000000000020000000000000000c000000000000000a000000000000000400000000000000040000000000000001c000000000000001c000000000000000d000000000000000680000000000000038000000000000000e00000000000000080000000000000002000000000000000140000000000000006000000000000000400000000000000028000000000000001c00000000000000040000000000000003000000000000000180000000000000014000000000000000800000000000000070000000000000003800000000000000340000000000000002000000000000000200000000000000020000000000000002400000000000000040000000000000005000000000000000180000000000000020000000000000000200000000000000030000000000000002800000000000000400000000000000004000000000000000700000000000000018000000000000002c000000000000000200000000000000040000000000000001000000000000000240000000000000002000000000000000500000000000000010000000000000002c0000000000000002000000000000000600000000000000010000000000000003400000000000000020000000000000007000000000000000080000000000000020000000000000000200000000000000090000000000000000800000000000000280000000000000002000000000000000b0000000000000000800000000000000340000000000000002000000000000000e0000000000000000800000000000000440000000000000002000000000000001200000000000000008000000000000005800000000000000020000000000000018000000000000000080000000000000078000000000000000200000000000000200000000000000000800000000000000a80000000000000002000000000000002d0000000000000000800000000000000f80000000000000002000000000000004300000000000000008000000000000017c00000000000000020000000000000068000000000000000080000000000000278000000000000000200000000000000ae0000000000000000800000000000004740000000000000002000000000000013c0000000000000000800000000000009000000000000000002000000000000028400000000000000008000000000000153000000000000000020000000000000600000000000000000080000000000003ddc000000000000000200000000000011c700000000000000008000000000000f7240000000000000002000000000000486e0000000000000000800000000000642f80000000000000002000000000001e2b50000000000000000800000000005b178c000000000000000200000000001c8a08000000000000000080000000017411a4c00000000000000020000000007c2562500000000000000008000000ad43af0684000000000000000200000040fa5de66d0000000000000000bffffff52a4ad246c0000000000000003ffffffbefdc0f068]

theorem loop_ok : nf 3 [0,1,4,1] [0,1] [0,1]
    (fun f => loop cert 3 [[0,1,4,1],[0,1,1],[0,1],[1]] f) = true := by
  decide +kernel

theorem base_goal : ∀ m, 2 ≤ m → m ≤ 63 → Goal m := by
  have c2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
  have c4 : (C (4:ℝ) : ℝ[X]) = 4 := map_ofNat C 4
  have hE1 : E 1 = X := by simp [E]
  have hE2 : E 2 = X + X^2 := by
    rw [E, hE1]; simp; ring
  have hE3 : E 3 = X + 4*X^2 + X^3 := by
    rw [E, hE2]; simp; rw [c2]; ring
  have p1 : toP [0,1] = E 1 := by simp [toP, hE1]
  have p3 : toP [0,1,4,1] = E 3 := by simp [toP, hE3]; rw [c4]; ring
  obtain ⟨f, hf, h⟩ := nf_spec 3 _ _ _ _ rfl rfl loop_ok
  have hf3 : NS f (W 3) := by rw [p1, p3] at hf; exact hf
  have h := loop_spec cert 3 [[0,1,4,1],[0,1,1],[0,1],[1]] f le_rfl (by
    intro i hi
    interval_cases i
    · exact ⟨p3, rfl⟩
    · refine ⟨?_, rfl⟩; simp [toP, hE2]; ring
    · exact ⟨p1, rfl⟩
    · refine ⟨?_, rfl⟩; simp [toP, E]) hf3 h
  intro m h1 h2
  have hl : cert.length = 62 := by decide +kernel
  have := h (m-2) (by rw [hl]; omega)
  have e : 3-1+(m-2) = m := by omega
  rw [e] at this; exact this

end Duk
theorem solution (m : ℕ) (hm : 2 ≤ m) :
    ∃ r : Fin m → ℝ, ∃ s : Fin (m+1) → ℝ,
      StrictMono r ∧ StrictMono s ∧ (∀ i, r i < 0) ∧ (∀ j, s j < 0) ∧
      revPoly (m+1)=Polynomial.X*(∏ i, (Polynomial.X-Polynomial.C (r i))) ∧
      revPoly (m+2)=Polynomial.X*(∏ j, (Polynomial.X-Polynomial.C (s j))) ∧
      ∀ i : Fin m, s i.castSucc < r i ∧ r i < s i.succ := by
  rw [Duk.revPoly_eq (m+1) (by omega), Duk.revPoly_eq (m+2) (by omega)]
  exact Duk.all_goal 63 (by norm_num) (fun m h1 h2 => Duk.base_goal m h1 h2)
    (fun n hn => Duk.key_all' n (by omega)) m hm

