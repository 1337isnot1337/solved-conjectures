import Conjectures.StickySubgroups.Topology
import Conjectures.StickySubgroups.Thompson

/-!
# Thompson's group in `H`

The maps `α` and `β` of Section 4 of the written proof, the group `V` of permutations of the words,
the elements `ρ` and `f`, the formulas (3), and the group `H₁` of all elements of `G` with trivial
labels.
-/

namespace StickySubgroups

theorem inv_app {Y : Type*} (g : Equiv.Perm Y) (x : Y) : g⁻¹ (g x) = x := g.symm_apply_apply x

theorem app_inv {Y : Type*} (g : Equiv.Perm Y) (x : Y) : g (g⁻¹ x) = x := g.apply_symm_apply x

namespace Data

variable {p : ℕ} [Fact p.Prime] (D : Data p)

/-- The letter `j` in `ℕ`. -/
abbrev nl (j : ℕ) : D.Letter := .inr j

/-- The map `α`. -/
def al (w : D.Word) : D.Word := D.nl 0 :: w

/-- The map `β`. -/
def be : D.Word → D.Word
  | [] => []
  | .inl b :: w => .inl b :: w
  | .inr j :: w => .inr (j + 1) :: w

@[simp] theorem be_nil : D.be [] = [] := rfl
@[simp] theorem be_inl (b : D.B) (w : D.Word) : D.be (.inl b :: w) = .inl b :: w := rfl
@[simp] theorem be_inr (j : ℕ) (w : D.Word) : D.be (.inr j :: w) = .inr (j + 1) :: w := rfl

/-- `X = α X ⊔ β X`. -/
def bin : Binary D.Word where
  a := D.al
  b := D.be
  a_inj := fun _ _ h => (List.cons.inj h).2
  b_inj := by
    rintro (_ | ⟨_ | _, _⟩) (_ | ⟨_ | _, _⟩) h <;> simp_all [be]
  a_ne_b := by
    rintro x (_ | ⟨_ | _, _⟩) h <;> simp [al, be] at h
  cover := by
    rintro (_ | ⟨_ | (_ | j), w⟩)
    · exact .inr ⟨[], rfl⟩
    · exact .inr ⟨_, D.be_inl _ _⟩
    · exact .inl ⟨w, rfl⟩
    · exact .inr ⟨.inr j :: w, rfl⟩
  ne := ⟨[]⟩

/-- Thompson's group `V`, acting on the words. -/
abbrev V : Subgroup (Equiv.Perm D.Word) := D.bin.V

@[simp] theorem letter_false (w : D.Word) : D.bin.letter false w = .inr 0 :: w := rfl
@[simp] theorem letter_true (w : D.Word) : D.bin.letter true w = D.be w := rfl

/-- The word with the letters `l` in `ℕ`. -/
def nw (l : List ℕ) : D.Word := l.map .inr

@[simp] theorem nw_nil : D.nw [] = [] := rfl
@[simp] theorem nw_cons (j : ℕ) (l : List ℕ) : D.nw (j :: l) = .inr j :: D.nw l := rfl
theorem nw_append (l l' : List ℕ) : D.nw (l ++ l') = D.nw l ++ D.nw l' := List.map_append

theorem be_append {w : D.Word} (hw : w ≠ []) (u : D.Word) : D.be (w ++ u) = D.be w ++ u := by
  rcases w with _ | ⟨_ | _, w⟩
  · exact absurd rfl hw
  · rfl
  · rfl

theorem be_ne_nil {w : D.Word} (hw : w ≠ []) : D.be w ≠ [] := by
  rcases w with _ | ⟨_ | _, w⟩ <;> simp_all

theorem φ_ne_nil {w : D.Word} (hw : w ≠ []) (s : List Bool) : D.bin.φ s w ≠ [] := by
  induction s with
  | nil => exact hw
  | cons d s ih => cases d <;> simp [D.be_ne_nil ih]

theorem φ_word_append {w : D.Word} (hw : w ≠ []) (u : D.Word) (s : List Bool) :
    D.bin.φ s (w ++ u) = D.bin.φ s w ++ u := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    cases d
    · simp [ih]
    · simp only [Binary.φ_cons, letter_true, ih, D.be_append (D.φ_ne_nil hw s)]

theorem be_iter_inl (n : ℕ) (b : D.B) (w : D.Word) : D.be^[n] (.inl b :: w) = .inl b :: w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, be_inl]

theorem be_iter_inr (n j : ℕ) (w : D.Word) : D.be^[n] (.inr j :: w) = .inr (j + n) :: w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, be_inr]; rfl

theorem be_iter_nil (n : ℕ) : D.be^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, be_nil]

/-- The weight of a word with letters in `ℕ`. -/
def wt (l : List ℕ) : ℕ := (l.map (· + 1)).sum

@[simp] theorem wt_nil : wt [] = 0 := rfl
@[simp] theorem wt_cons (j : ℕ) (l : List ℕ) : wt (j :: l) = j + 1 + wt l := by simp [wt]
theorem wt_append (l l' : List ℕ) : wt (l ++ l') = wt l + wt l' := by simp [wt]

/-- The products of copies of `α` and `β` are the maps `w ↦ y βⁿ(w)` with `y ∈ ℕ*`. -/
theorem decode (s : List Bool) : ∃ (l : List ℕ) (n : ℕ), s.length = wt l + n ∧
    ∀ w, D.bin.φ s w = D.nw l ++ D.be^[n] w := by
  induction s with
  | nil => exact ⟨[], 0, rfl, fun _ => rfl⟩
  | cons d s ih =>
    obtain ⟨l, n, h1, h2⟩ := ih
    cases d
    · exact ⟨0 :: l, n, by simp; omega, fun w => by simp [h2]⟩
    · rcases l with _ | ⟨j, l⟩
      · refine ⟨[], n + 1, by simp_all, fun w => ?_⟩
        simp only [Binary.φ_cons, h2, nw_nil, List.nil_append, letter_true,
          Function.iterate_succ_apply']
      · exact ⟨(j + 1) :: l, n, by simp_all; omega, fun w => by simp [h2]⟩

/-- All maps `w ↦ y βⁿ(w)` with `y ∈ ℕ*` are products of copies of `α` and `β`. -/
theorem encode (l : List ℕ) (n : ℕ) : ∃ s, ∀ w, D.bin.φ s w = D.nw l ++ D.be^[n] w := by
  have h0 : ∀ n w, D.bin.φ (List.replicate n true) w = D.be^[n] w := by
    intro n w
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, Binary.φ_cons, ih, Function.iterate_succ_apply']; rfl
  induction l with
  | nil => exact ⟨_, h0 n⟩
  | cons j l ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨List.replicate j true ++ false :: s, fun w => ?_⟩
    rw [Binary.φ_append, h0, Binary.φ_cons, hs, letter_false, be_iter_inr]
    simp

/-! ### The group `H₁` -/

/-- `H₁`: the elements all of whose labels are trivial. -/
def H1 : Subgroup (Equiv.Perm D.Word) where
  carrier := {g | ∃ n, D.Lab g 1 n}
  one_mem' := ⟨_, D.lab_one⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, by convert h.mul D h' using 1; ext; simp⟩
  inv_mem' := fun ⟨_, h⟩ => ⟨_, by convert h.inv D using 1; ext; simp⟩

theorem H1_le_H : D.H1 ≤ D.H := fun _ ⟨_, h⟩ =>
  ⟨⟨_, _, h⟩, fun x => by rw [D.cg_eq h]; simp⟩

theorem tau_mem_H1 (x y : D.Word) : D.tau x y ∈ D.H1 := by
  by_cases h : D.Inc x y
  · exact ⟨_, D.lab_tau h⟩
  · rw [tau, dite_eq_right h]; exact one_mem _

theorem lam_one_zero {i i' : D.Letter} (h : D.Lam 1 0 i i') : i' = i := by
  cases i with
  | inl b => exact h.trans (by simp)
  | inr j =>
    obtain ⟨k, hk, rfl⟩ := h
    congr 1; omega

theorem good_one {g : Equiv.Perm D.Word} {n : D.Word → ℤ} {x : D.Word} {i : D.Letter} :
    D.Good g 1 n x i ↔ ∃ i', D.Lam 1 (n x) i i' ∧ g (x ++ [i]) = g x ++ [i'] :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- A criterion for membership in `H₁`. -/
theorem mem_H1_of_local {g : Equiv.Perm D.Word} {F : Set D.Word} (hF : F.Finite)
    (h : ∀ v, ∃ k : ℤ, {i | ¬∃ i', D.Lam 1 k i i' ∧ g (v ++ [i]) = g v ++ [i']}.Finite)
    (h0 : ∀ v ∉ F, ∀ i, g (v ++ [i]) = g v ++ [i]) : g ∈ D.H1 := by
  classical
  choose k hk using h
  refine ⟨fun v => if v ∈ F then k v else 0, ?_, hF.subset fun v hv => ?_, fun _ _ => ⟨0, by simp⟩⟩
  · refine (hF.biUnion fun v _ => (hk v).image fun i => (v, i)).subset fun q hq => ?_
    obtain ⟨v, i⟩ := q
    rw [Set.mem_ofPred_eq, good_one] at hq
    by_cases hv : v ∈ F
    · refine Set.mem_biUnion hv ⟨i, ?_, rfl⟩
      simp only [hv, ite_true] at hq
      exact hq
    · refine absurd ⟨i, ?_, h0 v hv i⟩ hq
      simp only [hv, ite_false]
      exact D.lam_one i
  · by_contra c
    simp [c] at hv

/-- `V` is contained in `H₁`. -/
theorem V_le_H1 : D.V ≤ D.H1 := by
  rintro g ⟨N, hN⟩
  have hfin : {s : List Bool | s.length = N}.Finite := List.finite_length_eq Bool N
  refine D.mem_H1_of_local (hfin.image fun s => D.bin.φ s []) (fun v => ?_) fun v hv i => ?_
  · by_cases hv : v ∈ (fun s => D.bin.φ s []) '' {s : List Bool | s.length = N}
    · obtain ⟨s, hs, rfl⟩ := hv
      obtain ⟨t, ht⟩ := hN s (le_of_eq hs.symm)
      obtain ⟨l, n, -, hl⟩ := D.decode s
      obtain ⟨l', n', -, hl'⟩ := D.decode t
      refine ⟨(n' : ℤ) - n, ((Set.finite_lt_nat n).image Sum.inr).subset fun i hi => ?_⟩
      have e0 : D.bin.φ s [] = D.nw l := by rw [hl, be_iter_nil, List.append_nil]
      have e1 : g (D.nw l) = D.nw l' := by rw [← e0, ht, hl', be_iter_nil, List.append_nil]
      by_contra hc
      refine hi ?_
      simp only [e0]
      rw [e1]
      cases i with
      | inl b =>
        refine ⟨.inl b, by simp [Lam], ?_⟩
        have := ht [.inl b]
        rwa [hl, hl', be_iter_inl, be_iter_inl] at this
      | inr j =>
        have hj : n ≤ j := by
          by_contra hj
          exact hc ⟨j, by simpa using hj, rfl⟩
        refine ⟨.inr (j - n + n'), ⟨_, by omega, rfl⟩, ?_⟩
        have := ht [.inr (j - n)]
        rwa [hl, hl', be_iter_inr, be_iter_inr, Nat.sub_add_cancel hj] at this
    · refine ⟨0, Set.finite_empty.subset fun i hi => hi ⟨i, D.lam_one i, ?_⟩⟩
      obtain ⟨s, w, hs, rfl⟩ := D.bin.exists_rep N v
      have hw : w ≠ [] := by rintro rfl; exact hv ⟨s, hs, rfl⟩
      obtain ⟨t, ht⟩ := hN s hs.ge
      rw [← D.φ_word_append hw, ht, ht, D.φ_word_append hw]
  · obtain ⟨s, w, hs, rfl⟩ := D.bin.exists_rep N v
    have hw : w ≠ [] := by rintro rfl; exact hv ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := hN s hs.ge
    rw [← D.φ_word_append hw, ht, ht, D.φ_word_append hw]

theorem V_le_H : D.V ≤ D.H := D.V_le_H1.trans D.H1_le_H

/-- The swaps of words in `ℕ*` are in `V`. -/
theorem tau_mem_V (l l' : List ℕ) : D.tau (D.nw l) (D.nw l') ∈ D.V := by
  by_cases h : D.Inc (D.nw l) (D.nw l')
  swap
  · rw [tau, dite_eq_right h]; exact one_mem _
  obtain ⟨s, hs⟩ := D.encode l 0
  obtain ⟨t, ht⟩ := D.encode l' 0
  simp only [Function.iterate_zero, id] at hs ht
  have hst : Binary.Incomp s t := by
    refine ⟨fun ⟨r, hr⟩ => h.1 ?_, fun ⟨r, hr⟩ => h.2 ?_⟩
    · have := ht []
      rw [← hr, Binary.φ_append, hs, List.append_nil] at this
      exact ⟨_, this⟩
    · have := hs []
      rw [← hr, Binary.φ_append, ht, List.append_nil] at this
      exact ⟨_, this⟩
  have e : D.tau (D.nw l) (D.nw l') = D.bin.sw s t := by
    refine Equiv.ext fun v => ?_
    by_cases h1 : D.nw l <+: v
    · obtain ⟨w, rfl⟩ := h1
      rw [D.tau_left h, ← hs, D.bin.sw_left hst, ht]
    by_cases h2 : D.nw l' <+: v
    · obtain ⟨w, rfl⟩ := h2
      rw [D.tau_right h, ← ht, D.bin.sw_right hst, hs]
    rw [D.tau_off h h1 h2, D.bin.sw_other hst]
    · intro w hw; exact h1 ⟨w, by rw [← hs, hw]⟩
    · intro w hw; exact h2 ⟨w, by rw [← ht, hw]⟩
  rw [e]
  exact D.bin.sw_mem s t

/-! ### The elements `ρ` and `f`, and the formulas (3) -/

theorem incomp01 : Binary.Incomp [false] [true] := by decide +kernel
theorem incomp011 : Binary.Incomp [false, true] [true] := by decide +kernel

/-- The element `ρ`. -/
noncomputable def rho : Equiv.Perm D.Word := D.bin.sw [false] [true]

theorem rho_mem : D.rho ∈ D.V := D.bin.sw_mem _ _

theorem rho_al (w : D.Word) : D.rho (.inr 0 :: w) = D.be w := D.bin.sw_left incomp01 w
theorem rho_be (w : D.Word) : D.rho (D.be w) = .inr 0 :: w := D.bin.sw_right incomp01 w
theorem rho_mul_self : D.rho * D.rho = 1 := D.bin.sw_mul_self _ _
theorem rho_inv : D.rho⁻¹ = D.rho := D.bin.sw_inv _ _

/-- The element `f`. -/
noncomputable def ff : Equiv.Perm D.Word := D.bin.sw [false, true] [true] * D.bin.sw [false] [true]

theorem ff_mem : D.ff ∈ D.V := mul_mem (D.bin.sw_mem _ _) (D.bin.sw_mem _ _)

theorem ff_al (w : D.Word) : D.ff (.inr 0 :: w) = .inr 0 :: D.be w :=
  (D.bin.sw_right incomp011).mul D.bin (D.bin.sw_left incomp01) w

theorem ff_be_al (w : D.Word) : D.ff (D.be (.inr 0 :: w)) = .inr 0 :: .inr 0 :: w :=
  (D.bin.sw_fix (u := [false, false]) incomp011 (by decide +kernel) (by decide +kernel)).mul D.bin
    ((D.bin.sw_right incomp01).append D.bin [false]) w

theorem ff_be_be (w : D.Word) : D.ff (D.be (D.be w)) = D.be w :=
  (D.bin.sw_left incomp011).mul D.bin ((D.bin.sw_right incomp01).append D.bin [true]) w

/-- `X = α X ⊔ β X`. -/
theorem al_or_be (v : D.Word) : (∃ w, v = .inr 0 :: w) ∨ ∃ w, v = D.be w :=
  (D.bin.cover v).imp (fun ⟨w, h⟩ => ⟨w, h.symm⟩) fun ⟨w, h⟩ => ⟨w, h.symm⟩

theorem not_prefix_be (w : D.Word) (u : D.Word) : ¬(.inr 0 :: u : D.Word) <+: D.be w := by
  rintro ⟨r, hr⟩
  exact D.bin.a_ne_b _ _ hr

theorem copy0_al (h : Equiv.Perm D.Word) (w : D.Word) :
    D.copy [.inr 0] h (.inr 0 :: w) = .inr 0 :: h w := D.copy_append [.inr 0] w h

theorem copy0_be (h : Equiv.Perm D.Word) (w : D.Word) :
    D.copy [.inr 0] h (D.be w) = D.be w := D.copy_off (D.not_prefix_be w _) h

theorem rho_copy_be (h : Equiv.Perm D.Word) (w : D.Word) :
    (D.rho * D.copy [.inr 0] h * D.rho) (D.be w) = D.be (h w) := by
  simp only [Equiv.Perm.mul_apply, rho_be, copy0_al, rho_al]

theorem rho_copy_al (h : Equiv.Perm D.Word) (w : D.Word) :
    (D.rho * D.copy [.inr 0] h * D.rho) (.inr 0 :: w) = .inr 0 :: w := by
  simp only [Equiv.Perm.mul_apply, rho_al, copy0_be, rho_be]

/-- The first formula (3). -/
theorem formula3a (a : D.A) : D.rho * D.qx [.inr 0] a * D.rho = D.qx [] a := by
  refine Equiv.ext fun v => ?_
  have h : ∀ v, D.qx [] a v = D.lp a v := fun v => D.copy_append [] v _
  rw [h, qx_apply]
  obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := D.al_or_be v
  · rw [rho_copy_al, lp_cons, lt_inr]
  · rw [rho_copy_be]
    rcases w with _ | ⟨_ | _, w⟩ <;> simp [lp_nil, lp_cons]

theorem zroot_al (w : D.Word) : D.zroot (.inr 0 :: w) = .inr 0 :: D.zroot w := rfl

theorem zroot_be (w : D.Word) : D.zroot (D.be w) = D.be (D.zroot w) := by
  rcases w with _ | ⟨_ | _, w⟩ <;> rfl

theorem z_nil : D.z [] = D.zroot := Equiv.ext fun v => D.copy_append [] v _

/-- The second formula (3). -/
theorem formula3b : D.z [] = D.z [.inr 0] * (D.rho * D.z [.inr 0] * D.rho) := by
  refine Equiv.ext fun v => ?_
  rw [z_nil, Equiv.Perm.mul_apply, z]
  obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := D.al_or_be v
  · rw [rho_copy_al, copy0_al, zroot_al]
  · rw [rho_copy_be, copy0_be, zroot_be]

/-- The conjugate of a copy at `0` by `f`. -/
theorem conj_ff_al_be (h : Equiv.Perm D.Word) (w : D.Word) :
    (D.ff * D.copy [.inr 0] h * D.ff⁻¹) (.inr 0 :: D.be w) = .inr 0 :: D.be (h w) := by
  have e : D.ff⁻¹ (.inr 0 :: D.be w) = .inr 0 :: w := by rw [← ff_al, inv_app]
  simp only [Equiv.Perm.mul_apply, e, copy0_al, ff_al]

theorem conj_ff_be (h : Equiv.Perm D.Word) (w : D.Word) :
    (D.ff * D.copy [.inr 0] h * D.ff⁻¹) (D.be w) = D.be w := by
  rw [← ff_be_be]
  simp only [Equiv.Perm.mul_apply, inv_app, copy0_be]

theorem conj_ff_al_al (h : Equiv.Perm D.Word) (w : D.Word) :
    (D.ff * D.copy [.inr 0] h * D.ff⁻¹) (.inr 0 :: .inr 0 :: w) = .inr 0 :: .inr 0 :: w := by
  rw [← ff_be_al]
  simp only [Equiv.Perm.mul_apply, inv_app, copy0_be]

theorem copy00_al_al (h : Equiv.Perm D.Word) (w : D.Word) :
    D.copy [.inr 0, .inr 0] h (.inr 0 :: .inr 0 :: w) = .inr 0 :: .inr 0 :: h w :=
  D.copy_append [.inr 0, .inr 0] w h

theorem copy00_be (h : Equiv.Perm D.Word) (w : D.Word) :
    D.copy [.inr 0, .inr 0] h (D.be w) = D.be w := D.copy_off (D.not_prefix_be w _) h

theorem copy00_al_be (h : Equiv.Perm D.Word) (w : D.Word) :
    D.copy [.inr 0, .inr 0] h (.inr 0 :: D.be w) = .inr 0 :: D.be w := by
  refine D.copy_off (fun h' => ?_) h
  exact D.not_prefix_be w [] (List.cons_prefix_cons.1 h').2

/-- The third formula (3). -/
theorem formula3c : D.z [.inr 0] = D.ff * D.z [.inr 0] * D.ff⁻¹ * D.z [.inr 0, .inr 0] := by
  refine Equiv.ext fun v => ?_
  rw [Equiv.Perm.mul_apply, z, z]
  obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := D.al_or_be v
  · obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := D.al_or_be w
    · rw [copy00_al_al, conj_ff_al_al, copy0_al, zroot_al]
    · rw [copy00_al_be, conj_ff_al_be, copy0_al, zroot_be]
  · rw [copy00_be, conj_ff_be, copy0_be]

end Data

end StickySubgroups
