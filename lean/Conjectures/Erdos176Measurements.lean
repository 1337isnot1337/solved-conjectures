import Conjectures.Erdos176Labels

/-!
Jointly track the integer parts and subdivided fractional parts of many
linear measurements in at most ten times D squared dimensions.
-/
namespace E176
noncomputable section
open Finset Module
open scoped Classical

def K (B : ℕ) := 16 * B^3
def budget (B D : ℕ) := B^(242 * D^2)

theorem numcells {B D n r : ℕ} (hb : 10 ≤ B) (hd : 0 < D)
    (hn : n ≤ 2 * B^3) (hr : r ≤ 10*D^2) :
    (n*2*(2*(U B*K B)+1)+1)^(r+1) ≤ budget B D := by
  have hb1 : 1 ≤ B := by omega
  have h18 : 1 ≤ B^18 := one_le_pow₀ hb1
  have h4 : 133 ≤ B^4 := by
    exact (by decide : 133 ≤ 10^4).trans (Nat.pow_le_pow_left hb _)
  have hc : n*2*(2*(U B*K B)+1)+1 ≤ B^22 := by
    calc
      _ ≤ (2*B^3)*2*(2*(U B*K B)+1)+1 := by gcongr
      _ = 128*B^18 + 4*B^3+1 := by unfold U K; ring
      _ ≤ 133 * B^18 := by
        have : B^3 ≤ B^18 := Nat.pow_le_pow_right hb1 (by decide)
        omega
      _ ≤ B^4 * B^18 := by gcongr
      _ = B^22 := by ring
  have hr1 : r+1 ≤ 11*D^2 := by have := one_le_pow₀ (show 1 ≤ D from hd) (n:=2); omega
  calc
    _ ≤ (B^22)^(r+1) := Nat.pow_le_pow_left hc _
    _ ≤ (B^22)^(11*D^2) := Nat.pow_le_pow_right (one_le_pow₀ hb1) hr1
    _ = budget B D := by rw [budget, ← pow_mul]; ring

def readout (B : ℕ) (x : ℝ) : ℤ × ℤ :=
  (⌊x⌋, ⌊(U B:ℝ) * Int.fract x⌋)

theorem measurements {B D : ℕ} (hb : 10 ≤ B) (hd : 0 < D)
    {ι α : Type} [Fintype ι] [Fintype α] (hn : Fintype.card ι ≤ 2 * B^3)
    (hr : Fintype.card α ≤ 10*D^2) (l : ι → Dual ℝ (α → ℝ)) :
    ∃ W : Finset (ι → ℤ × ℤ), W.card ≤ budget B D ∧
      ∀ v, (∀ i, |l i v| ≤ (K B:ℝ)) → (fun i => readout B (l i v)) ∈ W := by
  let L : ι × Bool → Dual ℝ (α → ℝ) := fun p =>
    if p.2 then (U B:ℝ) • l p.1 else l p.1
  obtain ⟨W, hw, hmem⟩ := floors L (U B * K B)
  let dec := fun f : ι × Bool → ℤ => fun i =>
    (f (i,false), f (i,true) - (U B:ℤ) * f (i,false))
  refine ⟨W.image dec, card_image_le.trans (hw.trans ?_), ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_bool, finrank_pi] using
      numcells hb hd hn hr
  intro v hv
  have hu : (1:ℝ) ≤ (U B:ℝ) := by
    exact_mod_cast (one_le_pow₀ (show 1 ≤ B by omega) (n:=12))
  have he (i : ι × Bool) : |L i v| ≤ ((U B * K B:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    rcases i with ⟨i, _|_⟩
    · exact (hv i).trans (le_mul_of_one_le_left (by positivity) hu)
    change |(U B:ℝ) * l i v| ≤ _
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hv i) (by positivity)
  refine mem_image.mpr ⟨_, hmem v he, ?_⟩
  funext i
  change (⌊l i v⌋, ⌊(U B:ℝ) * l i v⌋ - (U B:ℤ)*⌊l i v⌋) = _
  unfold readout Int.fract
  rw [mul_sub, ← Int.cast_natCast (R:=ℝ) (U B), ← Int.cast_mul, Int.floor_sub_intCast]

variable {B D : ℕ}
abbrev Entry (B D : ℕ) := Fin B × Coord D
abbrev Track (B D : ℕ) := Entry B D → ℤ × ℤ

def L (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d i j : ℕ) (r : Fin D) :=
  yval B θ a j r + (i:ℝ) * yval B θ d j r

theorem Lbounds (θ : Fin D → ℝ) (a : ℤ) (d : ℕ) (i : Fin B) (j : ℕ) (r : Fin D) :
    0 ≤ L B θ a d i.val j r ∧ L B θ a d i.val j r ≤ B := by
  unfold L yval
  refine ⟨add_nonneg (Int.fract_nonneg _) (mul_nonneg (by positivity) (Int.fract_nonneg _)), ?_⟩
  exact (add_le_add (Int.fract_lt_one _).le
    (mul_le_of_le_one_right (Nat.cast_nonneg i.val) (Int.fract_lt_one _).le)).trans
      (by exact_mod_cast (show 1 + i.val ≤ B by omega))

def record (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d : ℕ) : Track B D :=
  fun p => readout B (L B θ a d p.1.val p.2.1.val p.2.2)

theorem tracks (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) (θ : Fin D → ℝ) :
    ∃ W : Finset (Track B D), W.card ≤ budget B D ∧ ∀ a d, record B θ a d ∈ W := by
  let l : Entry B D → Dual ℝ (Coord D × Bool → ℝ) :=
    fun p => LinearMap.proj (p.2,false) + (p.1.val:ℝ) • LinearMap.proj (p.2,true)
  have hn : Fintype.card (Entry B D) ≤ 2*B^3 := by
    simp only [Entry, Coord, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_left B (Nat.mul_le_mul hdb hdb)).trans (by nlinarith)
  have hr : Fintype.card (Coord D × Bool) ≤ 10*D^2 := by
    simp only [Coord, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith
  obtain ⟨W, hw, hm⟩ := measurements hb hd hn hr l
  refine ⟨W, hw, fun a d => ?_⟩
  let v : Coord D × Bool → ℝ := fun x =>
    yval B θ (if x.2 then d else a) x.1.1.val x.1.2
  apply hm v
  rintro ⟨i,j,r⟩
  obtain ⟨hlo,hhi⟩ := Lbounds θ a d i j.val r
  change |L B θ a d i.val j.val r| ≤ _
  rw [abs_of_nonneg hlo]
  apply hhi.trans
  have : B ≤ B^3 := Nat.le_self_pow (by decide) _
  exact_mod_cast (show B ≤ K B by unfold K; omega)

end
end E176
