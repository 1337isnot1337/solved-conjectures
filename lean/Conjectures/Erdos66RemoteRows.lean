module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteRows.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteFibers

/-! A stage of the projection table uses s independent new plane shifts
for each prefix of length l. The same s shifts serve all its continuations. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

abbrev Tests (F : Type*) := Fin 16 → Finset (F × F)

variable {F : Type*} {l s : ℕ} {C : ℝ}

theorem box_card {X : Type*} (B : Fin l → Finset X) (hb : ∀ i, ((B i).card : ℝ) ≤ C) :
    ((Fintype.piFinset B).card : ℝ) ≤ C^l := by
  rw [Fintype.card_piFinset,Nat.cast_prod]
  calc
    _ ≤ ∏ _i : Fin l, C := prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hb i)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

theorem start_le (h : l+s ≤ 16) : l ≤ 16 := by omega

def index (h : l+s ≤ 16) (j : Fin s) : Fin 16 := ⟨l+j.val,by omega⟩

variable [Field F]

def passes (D : Tests F) (f : Shifts F) (l : ℕ) (z : Planes F) : Prop :=
  ∀ i : Fin 16, i.val < l → z i - f i z ∈ D i

def window (h : l+s ≤ 16) (D : Tests F) (z : Planes F) (k : Row F s) : Prop :=
  ∀ j : Fin s, z (index h j) - k j ∈ D (index h j)

def patch (h : l+s ≤ 16) (f : Shifts F) (g : Row F l → Row F s) : Shifts F :=
  fun i z ↦ if hi : l ≤ i.val ∧ i.val < l+s then
    g (trunc (start_le h) z) ⟨i.val-l,by omega⟩ else f i z

theorem patch_prefix (h : l+s ≤ 16) {f : Shifts F} (hf : PrefixShift f)
    (g : Row F l → Row F s) : PrefixShift (patch h f g) := by
  intro i x y hxy
  unfold patch
  split_ifs with hi
  · have ht := (trunc_eq_iff (start_le h) x y).mpr
      (fun j hj ↦ hxy j (hj.trans_le hi.1))
    rw [ht]
  · exact hf i x y hxy

theorem patch_passes {h : l+s ≤ 16} {f : Shifts F} {g : Row F l → Row F s}
    {D : Tests F} {z : Planes F} (hp : passes D (patch h f g) (l+s) z) :
    passes D f l z ∧ window h D z (g (trunc (start_le h) z)) := by
  constructor
  · intro i hi
    have hx := hp i (by omega)
    simpa [patch,not_le.mpr hi] using hx
  · intro j
    have hx := hp (index h j) (show l+j.val < l+s from Nat.add_lt_add_left j.isLt l)
    simpa [patch,index,j.isLt] using hx

variable [Fintype F] {D : Tests F} {U : Endo F} {w : Planes F → ℝ}

def live (D : Tests F) (f : Shifts F) (l : ℕ) (U : Endo F) (v : Planes F) :=
  univ.filter fun x ↦ passes D f l (U (v-x))

def prefixKey (h : l+s ≤ 16) (U : Endo F) (v x : Planes F) :=
  trunc (start_le h) (U (v-x))

def rowPart (h : l+s ≤ 16) (D : Tests F) (U : Endo F) (v : Planes F)
    (S : Finset (Planes F)) (a : Row F l) (k : Row F s) :=
  (S.filter fun x ↦ prefixKey h U v x = a).filter fun x ↦ window h D (U (v-x)) k

theorem rowPart_cell (h : l+s ≤ 16) (D : Tests F) (U : Endo F) (v : Planes F)
    (S : Finset (Planes F)) (a : Row F l) (k : Row F s) :
    rowPart h D U v S a k ⊆ cell (start_le h) U v a :=
  fun _ hx ↦ mem_cell.mpr (mem_filter.mp (mem_filter.mp hx).1).2

theorem live_le_rows (h : l+s ≤ 16) (D : Tests F) (f : Shifts F)
    (g : Row F l → Row F s) (U : Endo F) (v : Planes F) (hw : ∀ x, 0 ≤ w x) :
    mass w (live D (patch h f g) (l+s) U v) ≤
      ∑ a, mass w (rowPart h D U v (live D f l U v) a (g a)) := by
  let S := (live D f l U v).filter fun x ↦ window h D (U (v-x)) (g (prefixKey h U v x))
  have hs : live D (patch h f g) (l+s) U v ⊆ S := by
    intro x hx
    obtain ⟨h1,h2⟩ := patch_passes (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,h2⟩
  apply (mass_mono hw hs).trans
  unfold mass
  rw [← sum_fiberwise S (prefixKey h U v)]
  refine sum_le_sum fun a _ ↦ sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ hw x)
  intro x hx
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  obtain ⟨hx'',ht⟩ := mem_filter.mp hx'
  rw [he] at ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx'',he⟩,ht⟩

theorem window_card (h : l+s ≤ 16)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (z : Planes F) :
    ((univ.filter (window h D z)).card : ℝ) ≤ (C * Fintype.card F)^s := by
  let B := fun j : Fin s ↦ D (index h j)
  refine (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun k : Row F s ↦ fun j ↦ z (index h j) - k j) ?_ ?_)).trans (box_card B (fun _ ↦ hd _))
  · exact fun _ hk ↦ Fintype.mem_piFinset.mpr (mem_filter.mp hk).2
  · exact fun _ _ _ _ he ↦ funext fun j ↦ by simpa using congrFun he j

theorem window_sum (h : l+s ≤ 16) (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F)
    (hw : ∀ x, 0 ≤ w x) (U : Endo F) (v : Planes F) (S : Finset (Planes F)) :
    (∑ k, mass w (S.filter fun x ↦ window h D (U (v-x)) k)) ≤
      (C * Fintype.card F)^s * mass w S := by
  unfold mass
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (window_card h hd _) (hw x)

theorem row_mean (h : l+s ≤ 16) (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F)
    (hw : ∀ x, 0 ≤ w x) (U : Endo F) (v : Planes F) (S : Finset (Planes F)) :
    (∑ a, (∑ k, mass w (rowPart h D U v S a k)) / Fintype.card (Row F s)) ≤
      (C / Fintype.card F)^s * mass w S := by
  rw [← sum_div]
  calc
    _ ≤ (∑ a, (C * Fintype.card F)^s * mass w
        (S.filter fun x ↦ prefixKey h U v x = a)) / Fintype.card (Row F s) :=
      div_le_div_of_nonneg_right (sum_le_sum fun _ _ ↦ window_sum h hd hw U v _) (by positivity)
    _ = _ := by
      rw [← mul_sum]
      unfold mass
      rw [sum_fiberwise,row_card,Nat.cast_pow,Nat.mul_comm 2 s,pow_mul,div_pow,mul_pow]
      have hp : (0 : ℝ) < (Fintype.card F : ℝ)^s := by positivity
      field_simp

end Erdos66.Remote
