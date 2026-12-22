import Conjectures.WidthSurfaceWord
import Conjectures.WidthSurfaceFill

/-!
# From a boundary walk to a wall
-/

namespace WidthSurface

open Relation

theorem next_iff {α : Type*} (l : List α) (x y : α) :
    Next l x y ↔ ∃ (i : ℕ) (h : i + 1 < l.length), l[i] = x ∧ l[i + 1] = y := by
  induction l with
  | nil => simp [Next]
  | cons a l ih => cases l with
    | nil => simp [Next]
    | cons b l =>
      simp only [Next, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨i, h, h1, h2⟩)
        · exact ⟨0, by simp, rfl, rfl⟩
        · exact ⟨i + 1, by simpa using h, by simpa using h1, by simpa using h2⟩
      · rintro ⟨_ | i, h, h1, h2⟩
        · exact .inl ⟨h1.symm, h2.symm⟩
        · exact .inr ⟨i, by simpa using h, by simpa using h1, by simpa using h2⟩

variable {X : Type*} {W : List (X × X)} {L : ℤ}

/-- The entry of a cyclic list at an integer index. -/
def dart (W : List (X × X)) (L : ℤ) (h : (W.length : ℤ) = 6 * L) (hL : 3 ≤ L) (i : ℤ) : X × X :=
  W[(i % (6 * L)).toNat]'(by
    have := Int.emod_nonneg i (b := 6 * L) (by omega)
    have := Int.emod_lt_of_pos i (b := 6 * L) (by omega)
    omega)

section
variable (h : (W.length : ℤ) = 6 * L) (hL : 3 ≤ L)

theorem dart_eq {i : ℤ} (n : ℕ) (hn : n < W.length) (e : i % (6 * L) = n) :
    dart W L h hL i = W[n] := by
  unfold dart
  congr 1
  omega

theorem dart_mem (i : ℤ) : dart W L h hL i ∈ W := List.getElem_mem _

theorem exists_dart {d : X × X} (hd : d ∈ W) : ∃ i, 0 ≤ i ∧ i < 6 * L ∧ dart W L h hL i = d := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hd
  exact ⟨n, by omega, by omega, dart_eq h hL n hn (Int.emod_eq_of_lt (by omega) (by omega))⟩

theorem dart_period (i : ℤ) : dart W L h hL (i + 6 * L) = dart W L h hL i := by
  unfold dart
  congr 2
  exact Int.add_emod_right _ _

theorem cyc_iff {d e : X × X} :
    Cyc W d e ↔ ∃ i, dart W L h hL i = d ∧ dart W L h hL (i + 1) = e := by
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · obtain ⟨i, hi, rfl, rfl⟩ := (next_iff _ _ _).1 h1
      exact ⟨i, dart_eq h hL i (by omega) (Int.emod_eq_of_lt (by omega) (by omega)),
        dart_eq h hL (i + 1) hi (by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; rfl)⟩
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at h1
      rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at h2
      obtain ⟨a, rfl⟩ := h1
      obtain ⟨b, rfl⟩ := h2
      refine ⟨-1, dart_eq h hL _ a ?_, dart_eq h hL 0 b (by simp)⟩
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  · rintro ⟨i, rfl, rfl⟩
    have a := Int.emod_nonneg i (b := 6 * L) (by omega)
    have b := Int.emod_lt_of_pos i (b := 6 * L) (by omega)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, i % (6 * L) = n := ⟨_, (Int.toNat_of_nonneg a).symm⟩
    rw [dart_eq h hL n (by omega) hn]
    by_cases c : n + 1 < W.length
    · rw [dart_eq h hL (n + 1) c]
      · exact .inl ((next_iff _ _ _).2 ⟨n, c, rfl, rfl⟩)
      · rw [Int.add_emod, hn, Int.emod_eq_of_lt (a := 1) (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)]
        push_cast; rfl
    · rw [dart_eq h hL 0 (by omega)]
      · right
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff, List.head?_eq_getElem?,
          List.getElem?_eq_some_iff]
        exact ⟨⟨by omega, by congr 1; omega⟩, ⟨by omega, rfl⟩⟩
      · rw [Int.add_emod, hn, Int.emod_eq_of_lt (a := 1) (by omega) (by omega),
          show (n : ℤ) + 1 = 6 * L by omega, Int.emod_self]
        rfl

variable (hW : Ring W)

include hW in
theorem dart_snd (i : ℤ) : (dart W L h hL i).2 = (dart W L h hL (i + 1)).1 :=
  hW.chain ((cyc_iff h hL).2 ⟨i, rfl, rfl⟩)

/-- The wall of a boundary walk. -/
def Ring.wall : Wall X L where
  w i := (dart W L h hL i).1
  three := hL
  period i := by rw [dart_period]
  symm i := by
    have := hW.symm (a := (dart W L h hL i).1) (b := (dart W L h hL i).2) (dart_mem h hL i)
    obtain ⟨j, -, -, hj⟩ := exists_dart h hL this
    refine ⟨j, ?_, ?_⟩
    · rw [hj, dart_snd h hL hW]
    · rw [← dart_snd h hL hW, hj]
  inj {i j} i0 i1 j0 j1 h1 h2 := by
    have e : dart W L h hL i = dart W L h hL j := by
      refine Prod.ext h1 ?_
      rw [dart_snd h hL hW, dart_snd h hL hW, h2]
    unfold dart at e
    have := (hW.nodup.getElem_inj_iff).1 e
    rw [Int.emod_eq_of_lt i0 i1, Int.emod_eq_of_lt j0 j1] at this
    omega
  irrefl i := by
    rw [← dart_snd h hL hW]
    exact hW.irrefl (dart_mem h hL i)
  norev i := by
    have := (cyc_iff h hL).2 ⟨i, rfl, rfl⟩
    have e : dart W L h hL (i + 1) = ((dart W L h hL i).2, (dart W L h hL (i + 2)).1) := by
      refine Prod.ext (dart_snd h hL hW i).symm ?_
      rw [dart_snd h hL hW, add_assoc]; rfl
    rw [e] at this
    exact hW.norev this
  link i j e := by
    have a := dart_mem h hL i
    have b := dart_mem h hL j
    rw [show dart W L h hL i = ((dart W L h hL i).1, (dart W L h hL (i + 1)).1) from
      Prod.ext rfl (dart_snd h hL hW i)] at a
    rw [show dart W L h hL j = ((dart W L h hL i).1, (dart W L h hL (j + 1)).1) from
      Prod.ext e.symm (dart_snd h hL hW j)] at b
    refine ReflTransGen.mono (fun x y hc => ?_) _ _ (hW.link a b)
    obtain ⟨k, h1, h2⟩ := (cyc_iff h hL).1 hc
    refine ⟨k + 1, by rw [h2], ?_, by rw [add_sub_cancel_right, h1]⟩
    rw [← dart_snd h hL hW, h2]

theorem Ring.wall_dart (i : ℤ) :
    dart W L h hL i = ((hW.wall h hL).w i, (hW.wall h hL).w (i + 1)) :=
  Prod.ext rfl (dart_snd h hL hW i)

theorem Ring.wall_edge {x y : X} : (∃ i, (hW.wall h hL).w i = x ∧ (hW.wall h hL).w (i + 1) = y) ↔
    (x, y) ∈ W := by
  constructor
  · rintro ⟨i, rfl, rfl⟩
    rw [← hW.wall_dart h hL]; exact dart_mem h hL i
  · intro hd
    obtain ⟨i, -, -, hi⟩ := exists_dart h hL hd
    rw [hW.wall_dart h hL] at hi
    exact ⟨i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩

end

end WidthSurface
