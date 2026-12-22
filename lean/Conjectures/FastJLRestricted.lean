import Conjectures.FastJLPolar
import Conjectures.FastJLTransfer

/-! Restricted isometry for every sparsity, using the same oblivious draw. -/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

variable {d s k : ℕ} {S : Finset (V (Fin d))} {δ u : ℝ}

def tests (S : Finset (V (Fin d))) (b : Bool × S × S) : V (Fin d) :=
  if b.1 then b.2.1.val+b.2.2.val else b.2.1.val-b.2.2.val

theorem Net.restricted (net : Net s S) (hδ : 0 < δ) (F : Lin (Fin d) (Fin k))
    (h : ∀ b, Preserves (δ/4) (tests S b) (F (tests S b))) :
    ∀ x, Sparse s x → Preserves δ x (F x) := by
  have h₁ (a : V (Fin d)) (ha : a ∈ S) (b : V (Fin d)) (hb : b ∈ S) :
      |diff F a b| ≤ δ/4 :=
    polar (by positivity) (net.ball _ ha).2 (net.ball _ hb).2
      (h (true,⟨a,ha⟩,⟨b,hb⟩)) (h (false,⟨a,ha⟩,⟨b,hb⟩))
  intro x hx
  obtain ⟨y,hy,he,hz⟩ := unit_form x
  have hh := net.diagonal (by positivity) h₁ (x:=y) ⟨hx.of_zero hz,hy⟩
  rw [preserves_abs]
  have e : F x = len x • F y := (congrArg F he).trans (map_smul F _ _)
  rw [e,en_smul,← len_sq x]
  calc
    _ = len x^2 * |en (F y)-en y| := by
      have hh' : len x^2 * en y = len x^2 := by rw [← en_smul,← he,len_sq]
      exact (congrArg abs (show len x^2 * en (F y)-len x^2 =
        len x^2 * (en (F y)-en y) by rw [mul_sub,hh'])).trans
          (by rw [abs_mul,abs_of_nonneg (sq_nonneg _)])
    _ ≤ len x^2 * (4*(δ/4)) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by ring

theorem Net.tests_size (net : Net s S) (hs : 0 < s) (hd : s ≤ d) :
    (Fintype.card (Bool × S × S):ℝ) ≤ exp (3 * budget d s) := by
  have hS := net.size
  rw [Fintype.card_fin] at hS
  have h₀ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hl := log_nonneg (show 1 ≤ (d:ℝ)/s from
    (one_le_div (by positivity)).mpr (by exact_mod_cast hd))
  have h₁ : 2 ≤ exp (budget d s) := by
    have ht : 1 ≤ budget d s := by unfold budget; nlinarith
    linarith [add_one_le_exp (budget d s)]
  rw [show 3 * budget d s = budget d s+(budget d s+budget d s) by ring,
    exp_add,exp_add]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat]
  gcongr

theorem Draw.restricted {F : Draw d k} (hp : F.pointwise (δ/4) (2*exp (-(5*(3*budget d s)))))
    (hs : 0 < s) (hd : s ≤ d) (hδ : 0 < δ) :
    5/6 ≤ avg (fun a => hit (∀ x, Sparse s x → Preserves δ x (F.map a x))) := by
  obtain ⟨S,hS⟩ := exist_net (I:=Fin d) hs (by simpa using hd)
  have h₀ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hl := log_nonneg (show 1 ≤ (d:ℝ)/s from
    (one_le_div (by positivity)).mpr (by exact_mod_cast hd))
  have hb : 1 ≤ 3 * budget d s := by unfold budget; nlinarith
  exact (Draw.many hp (tests S) (exp_slack hb (hS.tests_size hs hd))).trans
    (avg_mono fun a => hit_mono (hS.restricted hδ (F.map a)))

end
end FastJL
