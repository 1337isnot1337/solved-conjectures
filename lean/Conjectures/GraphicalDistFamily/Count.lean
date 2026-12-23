import Conjectures.GraphicalDistFamily.Core

/-! The numbers of core choices by hub value, and the finite sums that give the
coefficients for the 71-vertex graph. -/

namespace GraphicalDistFamily

open Polynomial

/-- The numbers of admissible page choices that do not, respectively do, point into
the hub. If `f` is false, no page may receive an arc from `u`. -/
def pageWeights (B f : Bool) : ℕ × ℕ :=
  if f then (if B then (1,2) else (2,1)) else (if B then (0,1) else (1,1))

/-- The part of a hub value that comes from `u` and `v`. -/
def hubBase (A : Bool) (c : Fin 3) : ℕ := (hubB A c).toNat + (hubG A c).toNat

/-- The number of choices at a hub with `n` pages that give the value `a`. If `f`
is false, only choices in which no page has early indegree one are counted. -/
def hubCount (n : ℕ) (A f : Bool) (a : ℕ) : ℕ := ∑ c : Fin 3, if hubBase A c ≤ a then
  Nat.choose n (a - hubBase A c) * (pageWeights (hubB A c) f).1^(n - (a - hubBase A c)) *
    (pageWeights (hubB A c) f).2^(a - hubBase A c) else 0

theorem coeff_linear_pow (p q n k : ℕ) :
    ((C p + C q * X : ℕ[X])^n).coeff k = n.choose k * p^(n-k) * q^k := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have term : ∀ m, ((C q * X)^m * (C p)^(n-m) * (n.choose m : ℕ[X])).coeff k =
      if k = m then q^m * p^(n-m) * n.choose m else 0 := by
    intro m
    rw [show (C q * X)^m * (C p)^(n-m) * (n.choose m : ℕ[X]) =
      C (q^m * p^(n-m) * n.choose m) * X^m by
        rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, C_mul, C_mul]; simp only [Nat.cast_id]; ring,
      coeff_C_mul_X_pow]
  simp only [term, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Whether `f` allows the choices at a hub. -/
def Allowed {m : ℕ} (A f : Bool) (x : Hub m) : Prop :=
  ∀ j, f = true ∨ pageD (hubB A x.1) (x.2 j) = false

instance {m : ℕ} (A f : Bool) (x : Hub m) : Decidable (Allowed A f x) :=
  inferInstanceAs (Decidable (∀ _, _))

theorem hub_generating (n : ℕ) (A f : Bool) :
    ∑ x : Hub n, (if Allowed A f x then X^(hubValue A x) else 0 : ℕ[X]) =
      ∑ c : Fin 3, X^(hubBase A c) *
        (C (pageWeights (hubB A c) f).1 + C (pageWeights (hubB A c) f).2 * X)^n := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  have one : ∀ B : Bool, (∑ d : Fin 3, (if f = true ∨ pageD B d = false then
      X^(pageH B d).toNat else 0 : ℕ[X])) =
      C (pageWeights B f).1 + C (pageWeights B f).2 * X := by
    intro B
    cases B <;> cases f <;> simp [Fin.sum_univ_three, pageD, pageH, pageWeights] <;> ring
  rw [← one, Fintype.sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.prod_ite_zero]
  simp only [Allowed, Finset.mem_univ, true_imp_iff, hubValue, hubBase, pow_add,
    Finset.prod_pow_eq_pow_sum, mul_ite, mul_zero]

theorem hubCount_eq (n : ℕ) (A f : Bool) (a : ℕ) : hubCount n A f a =
    (Finset.univ.filter fun x : Hub n => Allowed A f x ∧ hubValue A x = a).card := by
  have h := congrArg (fun P : ℕ[X] => P.coeff a) (hub_generating n A f)
  simp only [finsetSum_coeff, coeff_X_pow_mul', coeff_linear_pow] at h
  rw [hubCount, ← h, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases ok : Allowed A f x <;> simp [ok, coeff_X_pow, eq_comm]

theorem hubValue_lt {n : ℕ} (A : Bool) (x : Hub n) : hubValue A x < n+3 := by
  have h1 := Bool.toNat_le (hubB A x.1)
  have h2 := Bool.toNat_le (hubG A x.1)
  have h3 := Finset.sum_le_card_nsmul Finset.univ
    (fun j => (pageH (hubB A x.1) (x.2 j)).toNat) 1 fun _ _ => Bool.toNat_le _
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  unfold hubValue
  omega

/-- Sums over hub choices are weighted sums over hub values. -/
theorem sum_hub (n : ℕ) (A f : Bool) (g : ℕ → ℂ[X]) :
    ∑ x : Hub n, (if Allowed A f x then g (hubValue A x) else 0) =
      ∑ a ∈ Finset.range (n+3), (hubCount n A f a : ℂ[X]) * g a := by
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range (n+3)) (g := hubValue A) (fun x _ => Finset.mem_range.mpr (hubValue_lt A x))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const,
    nsmul_eq_mul, hubCount_eq, Finset.filter_filter]

/-! ### The finite sums -/

/-- The possible positive early indegrees of the clique part. -/
def low : Finset ℕ := Finset.Icc 1 10

/-- The number of choices at a hub with twenty pages with value in `T` or zero. -/
def lowCount (A f : Bool) (T : Finset ℕ) : ℕ := hubCount 20 A f 0 + ∑ a ∈ T, hubCount 20 A f a

/-- The number of hub choices with value above ten. -/
def highCount (A f : Bool) : ℕ := ∑ a ∈ Finset.Ico 11 23, hubCount 20 A f a

/-- The number of pairs of hub choices with the same value above ten. -/
def highPairs (A f : Bool) : ℕ := ∑ a ∈ Finset.Ico 11 23, hubCount 20 A f a^2

/-- The sum over the possible directions of `u v` when the values up to ten lie in `T`. -/
def direct (F : Bool → Bool → ℕ) (T : Finset ℕ) : ℕ :=
  if 1 ∈ T then F true true + F false true else F false false

/-- The number of orientations of the clique part with positive values in `T`. -/
def cliqueCount (T : Finset ℕ) : ℕ :=
  (1 + T.card)^18 * ∏ j ∈ Finset.range 9, (1 + (T.filter (· ≤ j+1)).card)

theorem cliqueCount_eq {T : Finset ℕ} (hT : T ⊆ low) :
    ∏ k ∈ Finset.range 28, (1 + (T.filter fun a => 1 ≤ a ∧ a ≤ min k 10).card) =
      cliqueCount T := by
  have b : ∀ a ∈ T, 1 ≤ a ∧ a ≤ 10 := fun a ha => Finset.mem_Icc.mp (hT ha)
  have h0 : T.filter (fun a => 1 ≤ a ∧ a ≤ min 0 10) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun a ha => by have := b a ha; omega
  have h1 : ∀ j ∈ Finset.range 9, 1 + (T.filter fun a => 1 ≤ a ∧ a ≤ min (j+1) 10).card =
      1 + (T.filter (· ≤ j+1)).card := by
    intro j hj
    have := Finset.mem_range.mp hj
    congr 2
    exact Finset.filter_congr fun a ha => by have := b a ha; omega
  have h2 : ∀ j ∈ Finset.range 18, 1 + (T.filter fun a => 1 ≤ a ∧ a ≤ min (10+j) 10).card =
      1 + T.card := by
    intro j _
    rw [Finset.filter_true_of_mem fun a ha => by have := b a ha; omega]
  rw [show (28:ℕ) = 10 + 18 from rfl, Finset.prod_range_add, Finset.prod_congr rfl h2,
    Finset.prod_range_succ', h0, Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range,
    cliqueCount]
  simp [mul_comm]

/-- The four coefficients that occur in the core sum for `T`. -/
def coreCoeff (T : Finset ℕ) : Fin 4 → ℕ :=
  ![direct (fun A f => lowCount A f T^2) T,
    direct (fun A f => 2*lowCount A f T*highCount A f + highPairs A f) T,
    direct (fun A f => highCount A f^2) T,
    direct highPairs T]

/-- The values of the finite sums, by the size of `T`. -/
def table : Fin 4 → Fin 11 → ℕ := ![
  ![1,
    39107266706368943095808,
    6763936791612297207254653776078,
    82017619726151531778256559501475840,
    82344147829085257426354248046875000000,
    16361133637476589323034406112680214528000,
    981784000608320952871691076060059591632800,
    22234609444186831826725454410548831080939520,
    210842186205930643651159329456176732776596480,
    834448264961189747901701760000000000000000000,
    1121829580852514785010091413943629755379884800],
  ![269131034375,
    1141887419483424444331065344,
    225918990003526982933088957682014,
    1136193129822991573033392148435697664,
    663017410132753193543437316894531250000,
    89641658785367761247422002932420758732800,
    4009709675375367556646515498493667691869360,
    71768099385874301683868696480798946770288640,
    559944931559010553166347248069686489580562560,
    1877322086952892330281793920000000000000000000,
    2185575325198660595037255332367354765977836800],
  ![1099513724929,
    8477033407325258595423748096,
    938191201380579114199654686461970,
    2907397273651513123508578950441861120,
    1180787364643431690712092590332031250000,
    120585719898319697258448470712831820431360,
    4302884369500761867453538982339123188234800,
    63823331685414715914931938277414316015616000,
    424270344483063490197313098110594328154473600,
    1237629911611349650779745920000000000000000000,
    1274281476119526496484046452892928789849056000],
  ![269128937221,
    1107285673874198678161063936,
    122548256995654722697865867554902,
    379769568051214472761745955839016960,
    154236612530237047369749755859375000000,
    15751128014956958945554040423553108541440,
    562050652007647972262497331342397802735440,
    8336720694356033593658188821985349546803200,
    55418970868568777275940036711041916902531200,
    161661489865025906839224960000000000000000000,
    166448984422688247019902803427122486426707200]]

set_option maxRecDepth 100000 in
theorem table_eq_0 : ∀ k : Fin 11,
    ∑ T ∈ Finset.powersetCard k.val low, cliqueCount T * coreCoeff T 0 = table 0 k := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_eq_1 : ∀ k : Fin 11,
    ∑ T ∈ Finset.powersetCard k.val low, cliqueCount T * coreCoeff T 1 = table 1 k := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_eq_2 : ∀ k : Fin 11,
    ∑ T ∈ Finset.powersetCard k.val low, cliqueCount T * coreCoeff T 2 = table 2 k := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table_eq_3 : ∀ k : Fin 11,
    ∑ T ∈ Finset.powersetCard k.val low, cliqueCount T * coreCoeff T 3 = table 3 k := by
  decide +kernel

theorem table_eq (i : Fin 4) (k : Fin 11) :
    ∑ T ∈ Finset.powersetCard k.val low, cliqueCount T * coreCoeff T i = table i k := by
  fin_cases i
  · exact table_eq_0 k
  · exact table_eq_1 k
  · exact table_eq_2 k
  · exact table_eq_3 k

end GraphicalDistFamily
