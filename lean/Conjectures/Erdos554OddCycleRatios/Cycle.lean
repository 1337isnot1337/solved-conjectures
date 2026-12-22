import Conjectures.Erdos554OddCycleRatios.Five
import Mathlib.Data.List.Chain
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An upper bound for a fixed odd cycle

We prove `R_k(C_{2l+1}) ≤ 1 + K^k k^{k/l}` with a constant `K` depending only on `l`. This is the
bound of Axenovich, Cames van Batenburg, Janzer, Michel and Rundström, with a larger constant than
their `4l - 2`. The weighted deletion argument is theirs. The chromatic number of a ball is bounded
here by a direct argument with breadth-first layers.
-/

namespace Erdos554OddCycleRatios

open Finset

set_option linter.unusedSectionVars false

section Paths

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
lemma exists_fresh {E : V → V → Prop} {H : Finset V} {D : ℕ}
    (hdeg : ∀ x ∈ H, D ≤ #{y ∈ H | E x y}) {x : V} (hx : x ∈ H) (A : Finset V) (hA : #A < D) :
    ∃ y ∈ H, E x y ∧ y ∉ A := by
  obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card (hA.trans_le (hdeg x hx))
  exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2, hy'⟩

open Classical in
lemma exists_path {E : V → V → Prop} {H : Finset V} {D : ℕ}
    (hdeg : ∀ x ∈ H, D ≤ #{y ∈ H | E x y}) (n : ℕ) : ∀ (A : Finset V) (u : V), u ∈ H → u ∉ A →
      #A + n < D → ∃ L : List V, L.length = n ∧ (u :: L).Nodup ∧ (u :: L).IsChain E ∧
        ∀ x ∈ u :: L, x ∈ H ∧ x ∉ A := by
  induction n with
  | zero =>
    intro A u hu huA _
    exact ⟨[], rfl, by simp, by simp, by simpa using ⟨hu, huA⟩⟩
  | succ n ih =>
    intro A u hu huA hc
    have hins := card_insert_le u A
    obtain ⟨w, hw, hE, hwA⟩ := exists_fresh hdeg hu (insert u A) (by omega)
    obtain ⟨L, h1, h2, h3, h4⟩ := ih (insert u A) w hw hwA (by omega)
    refine ⟨w :: L, by simp [h1], ?_, List.isChain_cons_cons.mpr ⟨hE, h3⟩, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun h => (h4 u h).2 (mem_insert_self _ _), h2⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hu, huA⟩
      · exact ⟨(h4 x hx).1, fun h => (h4 x hx).2 (mem_insert_of_mem h)⟩

open Classical in
/-- In a graph of large minimum degree whose edges join different classes, some path of a given odd
length joins different classes. -/
lemma exists_path_ne {W : Type} (cl : V → W) {E : V → V → Prop} (hsymm : ∀ x y, E x y → E y x)
    (hcl : ∀ x y, E x y → cl x ≠ cl y) {H : Finset V} (hH : H.Nonempty) {D : ℕ}
    (hdeg : ∀ x ∈ H, D ≤ #{y ∈ H | E x y}) (r : ℕ) : 2 * r + 10 ≤ D →
      ∃ x L b, (x :: L).length = 2 * r + 2 ∧ (x :: L).Nodup ∧ (x :: L).IsChain E ∧
        (x :: L).getLast? = some b ∧ cl x ≠ cl b := by
  suffices h : 2 * r + 10 ≤ D → ¬ ∀ x L b, (x :: L).length = 2 * r + 2 → (x :: L).Nodup →
      (x :: L).IsChain E → (∀ y ∈ x :: L, y ∈ H) → (x :: L).getLast? = some b → cl x = cl b by
    intro hD
    have := h hD
    push Not at this
    obtain ⟨x, L, b, h1, h2, h3, -, h5, h6⟩ := this
    exact ⟨x, L, b, h1, h2, h3, h5, h6⟩
  induction r with
  | zero =>
    intro hD hS
    obtain ⟨x, hx⟩ := hH
    obtain ⟨y, hy, hE, hne⟩ := exists_fresh hdeg hx {x} (by simp; omega)
    rw [mem_singleton] at hne
    refine hcl x y hE (hS x [y] y (by simp) (by simp [Ne.symm hne]) (by simpa using hE) ?_ (by simp))
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    exacts [hx, hy]
  | succ r ih =>
    intro hD hS
    apply ih (by omega)
    intro y1 L b hlen hnd hch hin hlast
    set P := y1 :: L with hP
    have hPc : #P.toFinset ≤ 2 * r + 2 := hlen ▸ List.toFinset_card_le P
    have hy1 : y1 ∈ H := hin y1 (by simp [hP])
    obtain ⟨u, hu, hEu, huP⟩ := exists_fresh hdeg hy1 P.toFinset (by omega)
    rw [List.mem_toFinset] at huP
    have hc2 := card_insert_le u P.toFinset
    obtain ⟨y', hy', hEy', hyA⟩ := exists_fresh hdeg hu (insert u P.toFinset) (by omega)
    rw [mem_insert, List.mem_toFinset, not_or] at hyA
    have huy1 : u ≠ y1 := fun e => huP (by rw [e, hP]; simp)
    have huy' : u ≠ y' := fun e => hyA.1 e.symm
    have e1 : cl y' = cl b := by
      apply hS y' (u :: P) b
      · simp only [List.length_cons] at hlen ⊢; rw [hlen]; ring
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, huP, hnd⟩
        rw [List.mem_cons, not_or]; exact hyA
      · rw [List.isChain_cons_cons, hP, List.isChain_cons_cons]
        exact ⟨hsymm _ _ hEy', hsymm _ _ hEu, hch⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hy'
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact hu
          · exact hin z hz
      · rw [hP] at hlast ⊢
        simpa using hlast
    obtain ⟨M, m1, m2, m3, m4⟩ := exists_path hdeg (2 * r + 2) {y1, y'} u hu
      (by simp [huy1, huy']) (by have := card_le_two (a := y1) (b := y'); omega)
    obtain ⟨b', hb'⟩ : ∃ b', (u :: M).getLast? = some b' :=
      ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    have aux : ∀ z, z ∈ H → E u z → z ∈ ({y1, y'} : Finset V) → cl z = cl b' := by
      intro z hz hE hz'
      apply hS z (u :: M) b'
      · simp only [List.length_cons, m1]; ring
      · rw [List.nodup_cons]
        exact ⟨fun h => (m4 z h).2 hz', m2⟩
      · rw [List.isChain_cons_cons]
        exact ⟨hsymm _ _ hE, m3⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hz
        · exact (m4 w hw).1
      · simpa using hb'
    have e2 := aux y1 hy1 (hsymm _ _ hEu) (by simp)
    have e3 := aux y' hy' hEy' (by simp)
    exact e2.trans (e3.symm.trans e1)

open Classical in
/-- Degenerate symmetric relations are colourable. -/
lemma degenerate_colour (E : V → V → Prop) (hsymm : ∀ x y, E x y → E y x)
    (hirr : ∀ x, ¬ E x x) (D : ℕ) (hD : 1 ≤ D)
    (h : ∀ H : Finset V, H.Nonempty → ∃ x ∈ H, #{y ∈ H | E x y} < D) :
    ∃ f : V → Fin D, ∀ x y, E x y → f x ≠ f y := by
  suffices hA : ∀ A : Finset V, ∃ f : V → Fin D, ∀ x ∈ A, ∀ y ∈ A, E x y → f x ≠ f y by
    obtain ⟨f, hf⟩ := hA univ
    exact ⟨f, fun x y => hf x (mem_univ _) y (mem_univ _)⟩
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => ⟨0, hD⟩, by simp⟩
    obtain ⟨v, hv, hd⟩ := h A hne
    obtain ⟨f, hf⟩ := ih (A.erase v) (erase_ssubset hv)
    obtain ⟨col, hcol⟩ : ∃ col : Fin D, col ∉ ({y ∈ A | E v y}).image f := by
      by_contra hc
      push Not at hc
      have : (univ : Finset (Fin D)) ⊆ ({y ∈ A | E v y}).image f := fun x _ => hc x
      have h1 := (card_le_card this).trans card_image_le
      simp at h1
      omega
    have hcol' : ∀ y ∈ A, E v y → f y ≠ col := fun y hy hvy e =>
      hcol (mem_image.mpr ⟨y, by simp [hy, hvy], e⟩)
    refine ⟨Function.update f v col, fun x hx y hy hxy => ?_⟩
    have hxyne : x ≠ y := fun e => hirr x (by rw [← e] at hxy; exact hxy)
    by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self, Function.update_of_ne hxyne.symm]
      exact (hcol' y hy hxy).symm
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self, Function.update_of_ne hxv]
        exact hcol' x hx (hsymm _ _ hxy)
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hf x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy

/-- No cycle on exactly `n` vertices, as a list of distinct vertices. -/
def NoCyc (n : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ a L b, (a :: L).length = n → (a :: L).Nodup → (a :: L).IsChain G.Adj →
    (a :: L).getLast? = some b → ¬ G.Adj b a

/-- Closing a path through the breadth-first tree. -/
lemma close_cycle {G : SimpleGraph V} (lay : V → ℕ) (par : V → V)
    (hpar : ∀ x, 1 ≤ lay x → G.Adj (par x) x ∧ lay (par x) + 1 = lay x) (j : ℕ) :
    ∀ (a : V) (L : List V) (b : V), (a :: L).getLast? = some b → (a :: L).Nodup →
      (a :: L).IsChain G.Adj → lay a = lay b → (∀ x ∈ a :: L, lay a ≤ lay x) →
      par^[j + 1] a = par^[j + 1] b → par^[j] a ≠ par^[j] b → j + 1 ≤ lay a →
      ¬ NoCyc ((a :: L).length + 2 * j + 1) G := by
  induction j with
  | zero =>
    intro a L b hb hnd hch hab hlay h1 _ hj hno
    have pa := hpar a hj
    have pb := hpar b (hab ▸ hj)
    simp only [zero_add, Function.iterate_one] at h1
    refine hno (par a) (a :: L) b (by simp) ?_ ?_ (by simpa using hb) (h1 ▸ pb.1.symm)
    · rw [List.nodup_cons]
      refine ⟨fun h => ?_, hnd⟩
      have := hlay _ h
      omega
    · rw [List.isChain_cons_cons]; exact ⟨pa.1, hch⟩
  | succ j ih =>
    intro a L b hb hnd hch hab hlay h1 h2 hj hno
    have pa := hpar a (by omega)
    have pb := hpar b (by omega)
    have hne : par a ≠ par b := by
      intro e
      apply h2
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
    refine ih (par a) (a :: L ++ [par b]) (par b) ?_ ?_ ?_ (by omega) ?_ ?_ ?_ (by omega) ?_
    · rw [← List.cons_append, List.getLast?_append]; simp
    · rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, hnd, by simp, ?_⟩
      · rw [List.mem_append, List.mem_singleton]
        rintro (h | h)
        · have := hlay _ h; omega
        · exact hne h
      · intro x hx y hy
        rw [List.mem_singleton] at hy
        subst hy
        intro e
        have := hlay _ hx
        rw [e] at this
        omega
    · rw [List.cons_append, List.isChain_cons_cons, ← List.cons_append, List.isChain_append]
      refine ⟨pa.1, hch, by simp, ?_⟩
      intro x hx y hy
      rw [hb] at hx
      simp at hx hy
      subst hx; subst hy
      exact pb.1.symm
    · intro x hx
      rw [List.mem_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | h | rfl
      · exact le_rfl
      · have := hlay x h; omega
      · omega
    · rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]; exact h1
    · rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]; exact h2
    · have : (par a :: (a :: L ++ [par b])).length + 2 * j + 1 =
          (a :: L).length + 2 * (j + 1) + 1 := by simp; ring
      rw [this]; exact hno

/-- The balls about `v`. -/
def Bl (G : SimpleGraph V) (v : V) : ℕ → V → Prop
  | 0, x => x = v
  | n + 1, x => Bl G v n x ∨ ∃ y, Bl G v n y ∧ G.Adj y x

lemma Bl_mono (G : SimpleGraph V) (v x : V) {m n : ℕ} (h : m ≤ n) : Bl G v m x → Bl G v n x := by
  induction n, h using Nat.le_induction with
  | base => exact id
  | succ n _ ih => exact fun h => Or.inl (ih h)

/-- The number of colours used for a ball of radius `l`. -/
def ballConst (l : ℕ) : ℕ := (l + 1) * (2 * l + 10) ^ l

open Classical in
/-- Balls of radius `l` in a graph without a cycle of length `2l+1` have bounded chromatic
number. -/
lemma ball_colour {G : SimpleGraph V} {l : ℕ} (hG : NoCyc (2 * l + 1) G) (v : V) :
    ∃ f : V → Fin (l + 1) × (Fin l → Fin (2 * l + 10)),
      ∀ x y, Bl G v l x → Bl G v l y → G.Adj x y → f x ≠ f y := by
  let lay : V → ℕ := fun x => if h : ∃ n, Bl G v n x then Nat.find h else 0
  have lay_le : ∀ n x, Bl G v n x → lay x ≤ n := by
    intro n x h
    have h' : ∃ n, Bl G v n x := ⟨n, h⟩
    simp only [lay, dite_eq_left h']
    exact Nat.find_min' h' h
  have lay_mem : ∀ n x, Bl G v n x → Bl G v (lay x) x := by
    intro n x h
    have h' : ∃ n, Bl G v n x := ⟨n, h⟩
    simp only [lay, dite_eq_left h']
    exact Nat.find_spec h'
  have hpar : ∀ x, ∃ p, 1 ≤ lay x → G.Adj p x ∧ lay p + 1 = lay x ∧ Bl G v (lay p) p := by
    intro x
    by_cases hx : 1 ≤ lay x
    · have h' : ∃ n, Bl G v n x := by
        by_contra h
        simp only [lay, dite_eq_right h] at hx
        omega
      obtain ⟨n, hn⟩ := h'
      have h1 := lay_mem n x hn
      obtain ⟨i, hi⟩ : ∃ i, lay x = i + 1 := ⟨lay x - 1, by omega⟩
      rw [hi] at h1
      rcases h1 with h1 | ⟨y, hy, hyx⟩
      · have := lay_le i x h1; omega
      · refine ⟨y, fun _ => ⟨hyx, ?_, lay_mem i y hy⟩⟩
        have h2 := lay_le i y hy
        have h3 := lay_le (lay y + 1) x (Or.inr ⟨y, lay_mem i y hy, hyx⟩)
        omega
    · exact ⟨x, fun h => absurd h hx⟩
  choose par hpar using hpar
  have hiter : ∀ n x, Bl G v (lay x) x → lay x = n → par^[n] x = v := by
    intro n
    induction n with
    | zero => intro x hx h; rw [h] at hx; exact hx
    | succ n ih =>
      intro x _ h
      obtain ⟨-, h1, h2⟩ := hpar x (by omega)
      rw [Function.iterate_succ_apply]
      exact ih _ h2 (by omega)
  let E : ℕ → V → V → Prop := fun j x y => G.Adj x y ∧ lay x = lay y ∧ j + 1 ≤ lay x ∧
    par^[j + 1] x = par^[j + 1] y ∧ par^[j] x ≠ par^[j] y
  have hcol : ∀ j : Fin l, ∃ f : V → Fin (2 * l + 10), ∀ x y, E j x y → f x ≠ f y := by
    intro j
    apply degenerate_colour (E j)
    · rintro x y ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1.symm, h2.symm, h2 ▸ h3, h4.symm, h5.symm⟩
    · rintro x ⟨h1, -⟩; exact G.loopless.irrefl x h1
    · omega
    · intro H hH
      by_contra hc
      push Not at hc
      obtain ⟨x, L, b, h1, h2, h3, h4, h5⟩ := exists_path_ne (fun x => par^[(j : ℕ)] x)
        (E := E j) (fun x y ⟨h1, h2, h3, h4, h5⟩ => ⟨h1.symm, h2.symm, h2 ▸ h3, h4.symm, h5.symm⟩)
        (fun x y h => h.2.2.2.2) hH hc (l - j - 1) (by omega)
      have hinv : ∀ (L : List V) (x : V), (x :: L).IsChain (E j) → ∀ y ∈ x :: L,
          lay y = lay x ∧ par^[(j : ℕ) + 1] y = par^[(j : ℕ) + 1] x := by
        intro L
        induction L with
        | nil => intro x _ y hy; simp at hy; subst hy; exact ⟨rfl, rfl⟩
        | cons z L ih =>
          intro x hch y hy
          rw [List.isChain_cons_cons] at hch
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨rfl, rfl⟩
          · obtain ⟨k1, k2⟩ := ih z hch.2 y hy
            exact ⟨k1.trans hch.1.2.1.symm, k2.trans hch.1.2.2.2.1.symm⟩
      have hbm : b ∈ x :: L := List.mem_of_getLast? h4
      have hb := hinv L x h3 b hbm
      have hlayx : (j : ℕ) + 1 ≤ lay x := by
        cases L with
        | nil => simp at h1
        | cons z L => rw [List.isChain_cons_cons] at h3; exact h3.1.2.2.1
      have hj := j.2
      refine close_cycle lay par (fun x hx => ⟨(hpar x hx).1, (hpar x hx).2.1⟩) j x L b h4 h2
        (h3.imp fun _ _ h => h.1) hb.1.symm (fun y hy => (hinv L x h3 y hy).1.ge) hb.2.symm h5
        hlayx ?_
      have : (x :: L).length + 2 * (j : ℕ) + 1 = 2 * l + 1 := by omega
      rw [this]; exact hG
  choose f hf using hcol
  refine ⟨fun x => (⟨min (lay x) l, by omega⟩, fun j => f j x), ?_⟩
  intro x y hx hy hxy he
  rw [Prod.mk.injEq] at he
  obtain ⟨he1, he2⟩ := he
  have h1 := lay_le l x hx
  have h2 := lay_le l y hy
  have h3 : lay x = lay y := by
    have := congrArg Fin.val he1
    simp only at this
    omega
  have hx' := lay_mem l x hx
  have hy' := lay_mem l y hy
  have hex : ∃ n, par^[n] x = par^[n] y :=
    ⟨lay x, (hiter _ x hx' rfl).trans (hiter _ y hy' h3.symm).symm⟩
  have hfind : Nat.find hex ≤ lay x :=
    Nat.find_min' hex ((hiter _ x hx' rfl).trans (hiter _ y hy' h3.symm).symm)
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0] at this
    exact hxy.ne this
  have hjl : j < l := by omega
  refine hf ⟨j, hjl⟩ x y ⟨hxy, h3, show j + 1 ≤ lay x by omega, ?_, ?_⟩ (congrFun he2 ⟨j, hjl⟩)
  · have := Nat.find_spec hex; rw [hj] at this; exact this
  · exact Nat.find_min hex (show j < Nat.find hex by omega)

end Paths

section Weight

open Classical in
/-- The weighted induction of Axenovich, Cames van Batenburg, Janzer, Michel and Rundström
(arXiv 2510.17981v1, Lemma 2.1). Here `κ` plays the role of `k^{1/l}`. -/
theorem cycle_weight {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (κ : ℝ) (hκ1 : 1 ≤ κ) (hκ : κ ^ l = k)
    (n : ℕ) : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ χ : V → V → Fin k, (∀ x y, χ x y = χ y x) → (∀ c, NoCyc (2 * l + 1) (colG χ c)) →
        ∑ x, 1 / (ballConst l * κ) ^ #(pal χ x) ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ hV χ hχ hcyc
  set K := (ballConst l : ℝ) with hK
  have hK1 : 1 ≤ K := by
    rw [hK]; exact_mod_cast (show 1 ≤ ballConst l by unfold ballConst; exact Nat.mul_pos (by omega) (by positivity))
  have hKκ : 1 ≤ K * κ := one_le_mul_of_one_le_of_one_le hK1 hκ1
  have hKκ0 : 0 < K * κ := by linarith
  set w : V → ℝ := fun x => 1 / (K * κ) ^ #(pal χ x) with hw
  have hw0 : ∀ x, 0 < w x := fun x => by positivity
  have hw1 : ∀ x, w x ≤ 1 := fun x => (div_le_one (by positivity)).mpr (one_le_pow₀ hKκ)
  change ∑ x, w x ≤ 1
  by_cases hsmall : Fintype.card V ≤ 1
  · calc ∑ x, w x ≤ ∑ _x : V, (1 : ℝ) := Finset.sum_le_sum fun x _ => hw1 x
      _ = Fintype.card V := by simp
      _ ≤ 1 := by exact_mod_cast hsmall
  push Not at hsmall
  obtain ⟨v, u0, hvu⟩ := Fintype.one_lt_card_iff.mp hsmall
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- a colour with large neighbourhood
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (univ : Finset (Fin k)), (∑ x ∈ univ.erase v, w x) ≤
      k * ∑ x with (colG χ c).Adj v x, w x := by
    apply Finset.exists_le_of_sum_le ⟨⟨0, hk⟩, mem_univ _⟩
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hk0.le
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset (subset_univ (univ.erase v))]
    · apply Finset.sum_le_sum
      intro x hx
      have hxv : v ≠ x := (mem_erase.mp hx).1.symm
      refine le_trans ?_ (Finset.single_le_sum (f := fun c => if (colG χ c).Adj v x then w x else 0)
        (fun c _ => by split_ifs; exacts [(hw0 x).le, le_rfl]) (mem_univ (χ v x)))
      rw [ite_eq_left (show (colG χ (χ v x)).Adj v x from ⟨hxv, rfl, hχ x v⟩)]
    · intro x _ hx
      have : x = v := by by_contra h; exact hx (mem_erase.mpr ⟨h, mem_univ _⟩)
      subst this
      simp
  set G := colG χ c with hG
  let b : ℕ → Finset V := fun i => {x | Bl G v i x}
  have memb : ∀ i x, x ∈ b i ↔ Bl G v i x := by intro i x; simp [b]
  have hbsub : ∀ i, b i ⊆ b (i + 1) := by
    intro i x hx; rw [memb] at hx ⊢; exact Or.inl hx
  obtain ⟨u, hu⟩ : ∃ u, G.Adj v u := by
    by_contra hno
    push Not at hno
    have h1 : 0 < ∑ x ∈ univ.erase v, w x :=
      Finset.sum_pos (fun x _ => hw0 x) ⟨u0, mem_erase.mpr ⟨hvu.symm, mem_univ _⟩⟩
    have h2 : ∑ x with G.Adj v x, w x = 0 := by simp [hno]
    rw [h2, mul_zero] at hc
    linarith
  have hvb : ∀ i, v ∈ b i := fun i => (memb i v).mpr (Bl_mono G v v (Nat.zero_le i) rfl)
  have hub : ∀ i, 1 ≤ i → u ∈ b i := fun i hi =>
    (memb i u).mpr (Bl_mono G v u hi (Or.inr ⟨v, rfl, hu⟩))
  have hb1 : ∑ x, w x ≤ k * ∑ x ∈ b 1, w x := by
    have e1 : insert v ({x | G.Adj v x} : Finset V) ⊆ b 1 := by
      intro x hx
      rw [mem_insert, mem_filter] at hx
      rcases hx with rfl | hx
      · exact hvb 1
      · exact (memb 1 x).mpr (Or.inr ⟨v, rfl, hx.2⟩)
    have e2 := Finset.sum_le_sum_of_subset_of_nonneg e1 fun x _ _ => (hw0 x).le
    rw [Finset.sum_insert (by simp)] at e2
    have e3 := Finset.add_sum_erase univ w (mem_univ v)
    have e4 : w v ≤ k * w v := le_mul_of_one_le_left (hw0 v).le (by exact_mod_cast hk)
    have e5 := mul_le_mul_of_nonneg_left e2 hk0.le
    rw [mul_add] at e5
    linarith
  -- a radius at which the ball does not expand
  obtain ⟨i, hi1, hil, hi⟩ : ∃ i, 1 ≤ i ∧ i ≤ l ∧
      ∑ x ∈ b (i + 1) \ b i, w x ≤ (κ - 1) * ∑ x ∈ b i, w x := by
    by_contra hno
    push Not at hno
    have grow : ∀ i, 1 ≤ i → i ≤ l → κ * ∑ x ∈ b i, w x < ∑ x ∈ b (i + 1), w x := by
      intro i h1 h2
      have h3 := hno i h1 h2
      have h4 := Finset.sum_sdiff (hbsub i) (f := w)
      linarith
    have hpow : ∀ m, m + 1 ≤ l → κ ^ (m + 1) * ∑ x ∈ b 1, w x < ∑ x ∈ b (m + 2), w x := by
      intro m
      induction m with
      | zero => intro h; have := grow 1 le_rfl h; simpa using this
      | succ m ihm =>
        intro h
        have h1 := ihm (by omega)
        have h2 := grow (m + 2) (by omega) h
        calc κ ^ (m + 1 + 1) * ∑ x ∈ b 1, w x = κ * (κ ^ (m + 1) * ∑ x ∈ b 1, w x) := by ring
          _ ≤ κ * ∑ x ∈ b (m + 2), w x := mul_le_mul_of_nonneg_left h1.le (by linarith)
          _ < _ := h2
    have h1 := hpow (l - 1) (by omega)
    rw [show l - 1 + 1 = l by omega, hκ] at h1
    have h2 : ∑ x ∈ b (l - 1 + 2), w x ≤ ∑ x, w x :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (hw0 x).le
    linarith
  -- a heavy independent class of the ball
  obtain ⟨f, hf⟩ := ball_colour (hcyc c) v
  obtain ⟨col, -, hcol⟩ : ∃ col ∈ (univ : Finset (Fin (l + 1) × (Fin l → Fin (2 * l + 10)))),
      ∑ x ∈ b i, w x ≤ K * ∑ x ∈ b i with f x = col, w x := by
    apply Finset.exists_le_of_sum_le ⟨f v, mem_univ _⟩
    rw [Finset.sum_const, ← Finset.mul_sum, Finset.sum_fiberwise, nsmul_eq_mul]
    apply le_of_eq
    congr 1
    rw [hK]
    simp [ballConst]
  set S : Finset V := {x ∈ b i | f x = col} with hS
  have hSb : S ⊆ b i := filter_subset _ _
  have hSind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rw [hS, mem_filter, memb] at hx hy
    exact hf x y (Bl_mono G v x hil hx.1) (Bl_mono G v y hil hy.1) hxy (hx.2.trans hy.2.symm)
  set Dl : Finset V := b (i + 1) \ S with hDl
  have hnbr : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ Dl := by
    intro x hx y hxy
    rw [hDl, mem_sdiff]
    exact ⟨(memb _ _).mpr (Or.inr ⟨x, (memb _ _).mp (hSb hx), hxy⟩), fun hy => hSind x hx y hy hxy⟩
  have hSc : ∀ x ∈ S, c ∈ pal χ x := by
    intro x hx
    rw [mem_pal_iff_adj hχ]
    by_cases hxv : x = v
    · rw [hxv]; exact ⟨u, hu⟩
    · have hxB := (memb _ _).mp (hSb hx)
      clear hx
      have : ∀ m, Bl G v m x → ∃ y, G.Adj x y := by
        intro m
        induction m with
        | zero => intro h; exact absurd h hxv
        | succ m ihm =>
          rintro (h | ⟨y, _, h⟩)
          · exact ihm h
          · exact ⟨y, h.symm⟩
      exact this i hxB
  obtain ⟨t, ht⟩ : ∃ t, t ∈ Dl := by
    by_cases hvS : v ∈ S
    · exact ⟨u, hnbr v hvS u hu⟩
    · exact ⟨v, mem_sdiff.mpr ⟨hvb _, hvS⟩⟩
  have hlt : Fintype.card {x // x ∉ Dl} < Fintype.card V :=
    Fintype.card_subtype_lt (x := t) (by simpa)
  let χ' : {x // x ∉ Dl} → {x // x ∉ Dl} → Fin k := fun x y => χ x y
  have h2 := ih _ (hV ▸ hlt) {x // x ∉ Dl} rfl χ' (fun x y => hχ _ _) (by
    intro c' a L b' h1 h2 h3 h4 h5
    have lift : ∀ x y : {x // x ∉ Dl}, (colG χ' c').Adj x y → (colG χ c').Adj x y :=
      fun x y h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩
    refine hcyc c' a (L.map Subtype.val) b' (by simpa using h1) ?_ ?_ ?_ (lift _ _ h5)
    · rw [← List.map_cons]; exact h2.map Subtype.val_injective
    · rw [← List.map_cons, List.isChain_map]
      exact h3.imp fun x y h => lift x y h
    · rw [← List.map_cons, List.getLast?_map, h4]; rfl)
  have hpal : ∀ x : {x // x ∉ Dl}, pal χ' x ⊆ pal χ x := by
    intro x c' hc'
    obtain ⟨y, h1, h2⟩ := mem_pal.mp hc'
    exact mem_pal.mpr ⟨y, fun e => h1 (Subtype.ext e), h2⟩
  let g : V → ℝ := fun x => if x ∈ S then K * κ * w x else w x
  have h3 : ∀ x : {x // x ∉ Dl}, g x ≤ 1 / (K * κ) ^ #(pal χ' x) := by
    intro x
    by_cases hx : (x : V) ∈ S
    · simp only [g, hx, ite_true]
      have hc' : c ∉ pal χ' x := by
        intro hc'
        obtain ⟨y, h1, h2⟩ := mem_pal.mp hc'
        exact y.2 (hnbr x hx y ⟨fun e => h1 (Subtype.ext e.symm), h2, by rw [hχ]; exact h2⟩)
      have h4 : #(pal χ' x) < #(pal χ x) :=
        card_lt_card ⟨hpal x, fun h => hc' (h (hSc x hx))⟩
      obtain ⟨d, hd⟩ : ∃ d, #(pal χ x) = d + 1 := ⟨#(pal χ x) - 1, by omega⟩
      have h6 : K * κ * w x = 1 / (K * κ) ^ d := by
        simp only [hw, hd, pow_succ]
        field_simp
      rw [h6]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hKκ (by omega))
    · simp only [g, hx, ite_false]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hKκ (card_le_card (hpal x)))
  have h4 : ∑ x with x ∉ Dl, g x ≤ 1 := by
    rw [Finset.sum_subtype (p := fun x => x ∉ Dl) _ (by simp) g]
    exact (Finset.sum_le_sum fun x _ => h3 x).trans h2
  have h6 : ∑ x with x ∉ Dl, g x = K * κ * ∑ x ∈ S, w x + ∑ x with x ∉ b (i + 1), w x := by
    have hSb' : S ⊆ b (i + 1) := hSb.trans (hbsub i)
    have : ({x | x ∉ Dl} : Finset V) = S ∪ univ.filter (fun x => x ∉ b (i + 1)) := by
      ext x
      have := fun h : x ∈ S => hSb' h
      simp only [hDl, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
      tauto
    rw [this, Finset.sum_union, Finset.mul_sum]
    · congr 1
      · exact Finset.sum_congr rfl fun x hx => by simp [g, hx]
      · apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ∉ S := fun h => (mem_filter.mp hx).2 (hSb' h)
        simp [g, hx']
    · rw [Finset.disjoint_left]
      intro x hx hx'
      exact (mem_filter.mp hx').2 (hSb' hx)
  have h7 : ∑ x, w x = ∑ x ∈ b (i + 1), w x + ∑ x with x ∉ b (i + 1), w x := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ b (i + 1))]
    congr 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have h8 := Finset.sum_sdiff (hbsub i) (f := w)
  have h9 : κ * ∑ x ∈ b i, w x ≤ K * κ * ∑ x ∈ S, w x := by
    calc _ ≤ κ * (K * ∑ x ∈ S, w x) := mul_le_mul_of_nonneg_left hcol (by linarith)
      _ = _ := by ring
  linarith

open SimpleGraph in
lemma cycle_of_list {V : Type} {G : SimpleGraph V} {n : ℕ} {a b : V} {L : List V}
    (h1 : (a :: L).length = n) (h2 : (a :: L).Nodup) (h3 : (a :: L).IsChain G.Adj)
    (h4 : (a :: L).getLast? = some b) (h5 : G.Adj b a) :
    ∃ f : Fin n → V, Function.Injective f ∧ ∀ i j, (cycleGraph n).Adj i j → G.Adj (f i) (f j) := by
  subst h1
  set Q := a :: L with hQ
  rw [List.isChain_iff_getElem] at h3
  have hstep : ∀ i j : Fin Q.length, (j - i).val = 1 → G.Adj Q[i] Q[j] := by
    intro i j hij
    have hi := i.2
    have hj := j.2
    rw [Fin.sub_def] at hij
    simp only at hij
    by_cases h : (i : ℕ) + 1 < Q.length
    · have hji : (j : ℕ) = i + 1 := by
        rcases Nat.lt_or_ge (Q.length - i + j) Q.length with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at hij; omega
        · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at hij; omega
      have := h3 i h
      simp only [Fin.getElem_fin, hji]
      exact this
    · have hie : (i : ℕ) = Q.length - 1 := by omega
      have hj0 : (j : ℕ) = 0 := by
        rcases Nat.lt_or_ge (Q.length - i + j) Q.length with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at hij; omega
        · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at hij; omega
      have e1 : Q[i] = b := by
        rw [List.getLast?_eq_getElem?] at h4
        simp only [Fin.getElem_fin, hie]
        rw [List.getElem?_eq_getElem (by omega)] at h4
        exact Option.some.inj h4
      have e2 : Q[j] = a := by simp only [Fin.getElem_fin, hj0]; simp [hQ]
      rw [e1, e2]; exact h5
  refine ⟨fun i => Q[i], ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff h2).mp hij)
  · intro i j hij
    rw [cycleGraph_adj'] at hij
    rcases hij with h | h
    · exact (hstep j i h).symm
    · exact hstep i j h

open SimpleGraph in
/-- **Upper bound for a fixed odd cycle.** For every `l ≥ 1` there is a constant `K` with
`R_k(C_{2l+1}) ≤ 1 + K^k k^{k/l}` for all `k ≥ 1`. -/
theorem multicolorRamsey_oddCycle_le (l : ℕ) (hl : 1 ≤ l) (k : ℕ) (hk : 1 ≤ k) :
    (multicolorRamsey k (cycleGraph (2 * l + 1)) : ℝ) ≤
      1 + (ballConst l : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / l) := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set κ : ℝ := (k : ℝ) ^ (1 / (l : ℝ)) with hκd
  have hκ1 : 1 ≤ κ := Real.one_le_rpow hk1 (by positivity)
  have hκ : κ ^ l = k := by
    rw [hκd, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le, one_div_mul_cancel hl0.ne', Real.rpow_one]
  have hκk : κ ^ k = (k : ℝ) ^ ((k : ℝ) / l) := by
    rw [hκd, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; congr 1; ring
  rw [← hκk, ← mul_pow]
  have hK1 : (1 : ℝ) ≤ ballConst l := by
    exact_mod_cast (show 1 ≤ ballConst l by unfold ballConst; exact Nat.mul_pos (by omega) (by positivity))
  have hKκ : 1 ≤ ballConst l * κ := one_le_mul_of_one_le_of_one_le hK1 hκ1
  set M := (ballConst l * κ) ^ k with hM
  have hM0 : 0 < M := by positivity
  have hle : multicolorRamsey k (cycleGraph (2 * l + 1)) ≤ ⌊M⌋₊ + 1 := by
    apply multicolorRamsey_le_of_fun (by omega)
    intro χ hχ
    by_contra hno
    push Not at hno
    have h5 : ∀ c, NoCyc (2 * l + 1) (colG χ c) := by
      intro c a L b h1 h2 h3 h4 h5
      obtain ⟨f, hf, hadj⟩ := cycle_of_list h1 h2 h3 h4 h5
      obtain ⟨x, y, hxy, hne⟩ := hno c f hf
      exact hne (hadj x y hxy).2.1
    have h6 := cycle_weight hk hl κ hκ1 hκ _ (Fin (⌊M⌋₊ + 1)) rfl χ hχ h5
    have h7 : ∑ x : Fin (⌊M⌋₊ + 1), 1 / M ≤ ∑ x, 1 / (ballConst l * κ) ^ #(pal χ x) := by
      apply Finset.sum_le_sum
      intro x _
      apply one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hKκ _)
      simpa using card_le_univ (pal χ x)
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at h7
    have h8 := h7.trans h6
    rw [div_le_iff₀ hM0] at h8
    have h9 := Nat.lt_floor_add_one M
    push_cast at h8
    linarith
  calc (multicolorRamsey k (cycleGraph (2 * l + 1)) : ℝ) ≤ ((⌊M⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ ≤ 1 + M := by push_cast; have := Nat.floor_le hM0.le; linarith

end Weight

end Erdos554OddCycleRatios
