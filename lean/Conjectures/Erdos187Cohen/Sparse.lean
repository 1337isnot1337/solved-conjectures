import Conjectures.Erdos187Cohen.Costs
import Conjectures.Erdos187Cohen.Local

/-!
# Choosing the sparse bits
-/

namespace Erdos187Cohen

open Finset

/-- Values of a key. -/
abbrev Key := (ℕ → ℤ) × ℤ

/-- The levels in use. -/
def lvls (J : ℕ) : Finset ℕ := Icc 1000 J

theorem mem_lvls {J j : ℕ} : j ∈ lvls J ↔ 1000 ≤ j ∧ j ≤ J := mem_Icc

/-- The levels which can vary on a progression of band `i`. -/
def act (i J : ℕ) : Finset ℕ := (lvls J).filter (· ≤ i + 2)

/-- The labels of the levels in `I`. -/
noncomputable def WI (I : Finset ℕ) (n : ℤ) (j : ℕ) : Lab := if j ∈ I then (lv j).lab n else 0

/-- The sum of the sparse bits of the levels in `I`. -/
noncomputable def pert (b : ℕ → Key → ZMod 2) (I : Finset ℕ) (n : ℤ) : ZMod 2 :=
  ∑ j ∈ I, b j ((lv j).key n)

theorem mem_act {i J j : ℕ} : j ∈ act i J ↔ (1000 ≤ j ∧ j ≤ J) ∧ j ≤ i + 2 := by
  simp [act, mem_lvls]

attribute [irreducible] act lvls

theorem union_count {α γ : Type*} [DecidableEq α] {S : Finset α} {C : Set γ} {B : γ → Finset α}
    {e f w N : ℕ} (hC : Bd C e) (h : ∀ x ∈ S, ∃ c ∈ C, x ∈ B c)
    (hB : ∀ c ∈ C, (B c).card * 2 ^ w ≤ N) (hf : e + f ≤ w) : S.card * 2 ^ f ≤ N := by
  classical
  obtain ⟨F, h1, h2⟩ := hC
  have h3 : S ⊆ (F.filter (· ∈ C)).biUnion B := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := h x hx
    exact mem_biUnion.2 ⟨c, mem_filter.2 ⟨h1 c hc, hc⟩, hxc⟩
  have h4 : S.card * 2 ^ w ≤ 2 ^ e * N := by
    calc _ ≤ (∑ c ∈ F.filter (· ∈ C), (B c).card) * 2 ^ w := by
          gcongr; exact (card_le_card h3).trans card_biUnion_le
      _ ≤ ∑ c ∈ F.filter (· ∈ C), N := by
          rw [sum_mul]; exact sum_le_sum fun c hc => hB c (mem_filter.1 hc).2
      _ = (F.filter (· ∈ C)).card * N := by simp
      _ ≤ _ := by gcongr; exact (card_filter_le _ _).trans h2
  have h5 : (S.card * 2 ^ f) * 2 ^ e ≤ N * 2 ^ e := by
    calc _ = S.card * 2 ^ (e + f) := by rw [pow_add]; ring
      _ ≤ S.card * 2 ^ w := by gcongr
      _ ≤ _ := by linarith
  exact Nat.le_of_mul_le_mul_right h5 (Nat.two_pow_pos _)

/-! ### Words over all active levels -/

theorem relAll_bd {i : ℕ} (J : ℕ) (hi : 1000 ≤ i) :
    Bd {ρ : Fin (2 ^ (40 * i)) → ℕ → Lab | ∃ (a d : ℤ) (t₀ g : ℕ), 0 < g ∧
      t₀ + g < 2 ^ (40 * i) ∧
      WI (act i J) (a + ((t₀ + g : ℕ) : ℤ) * d) = WI (act i J) (a + (t₀ : ℤ) * d) ∧
      ρ = fun (t : Fin (2 ^ (40 * i))) j => if j ∈ act i J then (lv j).rel a (a + ((t : ℕ) : ℤ) * d) else 0}
      (2 ^ (6 * i + 23)) := by
  classical
  have h := Bd.pi (act i J) _ (fun _ => 2 ^ (5 * i + 21)) (fun _ => 0)
    (fun j hj => rel_cost hi (mem_act.1 hj).1.1 (mem_act.1 hj).2)
  refine (h.mono le_rfl ((sum_levels (act i J) (fun j hj => (mem_act.1 hj).2) _
    (fun _ _ => le_rfl)).trans (pow_mono (by omega)))).code (fun w t j => w j t) ?_
  rintro ρ ⟨a, d, t₀, g, hg, hgk, hret, rfl⟩
  refine ⟨fun j t => if j ∈ act i J then (lv j).rel a (a + ((t : ℕ) : ℤ) * d) else 0,
    ⟨fun j hj => ⟨a, d, t₀, g, hg, hgk, ?_, ?_⟩, fun j hj => ?_⟩, rfl⟩
  · have := congrFun hret j
    simpa only [WI, hj, ite_true] using this
  · funext t; simp only [hj, ite_true]
  · funext t; simp only [hj, ite_false]; rfl

theorem keyAll_bd {i : ℕ} (J : ℕ) (hi : 1000 ≤ i) :
    Bd {w : ℕ → Fin (2 ^ (40 * i)) → Key | ∃ a d : ℤ,
      (∀ j ∈ act i J, 4 * i < 5 * j → (lv j).Short a d (2 ^ (40 * i))) ∧
      w = fun j (t : Fin (2 ^ (40 * i))) => if j ∈ act i J then (lv j).key (a + ((t : ℕ) : ℤ) * d) else 0}
      (2 ^ (38 * i - 77)) := by
  classical
  have h := Bd.pi (act i J) _ (fun _ => 2 ^ (37 * i - 79)) (fun _ => 0)
    (fun j hj => key_cost hi (mem_act.1 hj).1.1 (mem_act.1 hj).2)
  refine h.mono ?_ ((sum_levels (act i J) (fun j hj => (mem_act.1 hj).2) _
    (fun _ _ => le_rfl)).trans (pow_mono (by omega)))
  rintro w ⟨a, d, hs, rfl⟩
  refine ⟨fun j hj => ⟨a, d, hs j hj, ?_⟩, fun j hj => ?_⟩
  · funext t; simp only [hj, ite_true]; rfl
  · funext t; simp only [hj, ite_false]; rfl

theorem colorings_bd {T β : Type*} [Fintype T] [DecidableEq β] (ρ : T → β) :
    Bd {g : T → ZMod 2 | ∃ ξ : β → ZMod 2, g = fun t => ξ (ρ t)}
      (Finset.univ.image ρ).card := by
  classical
  have h : Bd (Set.univ : Set (↥(Finset.univ.image ρ) → ZMod 2)) (Finset.univ.image ρ).card :=
    Bd.univ_of_card (by simp [ZMod.card]) _
  refine h.code (fun f t => f ⟨ρ t, mem_image_of_mem _ (mem_univ _)⟩) ?_
  rintro g ⟨ξ, rfl⟩
  exact ⟨fun x => ξ x, Set.mem_univ _, rfl⟩

theorem card_image_le_of_factor {T β γ : Type*} [Fintype T] [DecidableEq β] [DecidableEq γ]
    [Nonempty γ] (f : T → β) (g : T → γ) (h : ∀ s t, f s = f t → g s = g t) :
    (Finset.univ.image g).card ≤ (Finset.univ.image f).card := by
  classical
  have hf : Function.FactorsThrough g f := fun s t hst => h s t hst
  have : Finset.univ.image g = (Finset.univ.image f).image
      (Function.extend f g fun _ => Classical.arbitrary γ) := by
    rw [image_image]
    refine image_congr fun t _ => ?_
    exact (hf.extend_apply _ t).symm
  rw [this]; exact card_image_le

theorem rel_iff (I : Finset ℕ) (a n n' : ℤ) :
    ((fun j => if j ∈ I then (lv j).rel a n else 0) =
      fun j => if j ∈ I then (lv j).rel a n' else 0) ↔ WI I n = WI I n' := by
  constructor
  · intro h; funext j
    have := congrFun h j
    unfold WI
    split_ifs with hj
    · simp only [hj, ite_true] at this; exact ((lv j).rel_eq_iff a n n').1 this
    · rfl
  · intro h; funext j
    have := congrFun h j
    unfold WI at this
    split_ifs with hj
    · simp only [hj, ite_true] at this; exact ((lv j).rel_eq_iff a n n').2 this
    · rfl

/-- Words of colors of the labels with a return and few labels. -/
theorem colorWords_bd {i : ℕ} (J V : ℕ) (hi : 1000 ≤ i) :
    Bd {u : Fin (2 ^ (40 * i)) → ZMod 2 | ∃ (a d : ℤ) (t₀ g : ℕ), 0 < g ∧
      t₀ + g < 2 ^ (40 * i) ∧
      WI (act i J) (a + ((t₀ + g : ℕ) : ℤ) * d) = WI (act i J) (a + (t₀ : ℤ) * d) ∧
      (∃ F : Finset (ℕ → Lab), F.card ≤ V ∧
        ∀ t : Fin (2 ^ (40 * i)), WI (act i J) (a + ((t : ℕ) : ℤ) * d) ∈ F) ∧
      ∃ ξ : (ℕ → Lab) → ZMod 2, u = fun t : Fin (2 ^ (40 * i)) =>
        ξ (WI (act i J) (a + ((t : ℕ) : ℤ) * d))} (2 ^ (6 * i + 23) + V) := by
  classical
  refine (relAll_bd J hi).bind (G := fun ρ => {u | (Finset.univ.image ρ).card ≤ V ∧
    ∃ ξ : (ℕ → Lab) → ZMod 2, u = fun t => ξ (ρ t)}) ?_ ?_
  · intro ρ _
    by_cases h : (Finset.univ.image ρ).card ≤ V
    · exact (colorings_bd ρ).mono (fun u hu => hu.2) h
    · exact ⟨∅, fun u hu => absurd hu.1 h, by simp⟩
  · rintro u ⟨a, d, t₀, g, hg, hgk, hret, ⟨F, hF, hFm⟩, ξ, rfl⟩
    refine ⟨_, ⟨a, d, t₀, g, hg, hgk, hret, rfl⟩, ?_, ?_⟩
    · refine (card_image_le_of_factor
        (fun t : Fin (2 ^ (40 * i)) => WI (act i J) (a + ((t : ℕ) : ℤ) * d)) _ ?_).trans
        ((card_le_card ?_).trans hF)
      · intro s t hst
        exact (rel_iff _ a _ _).2 hst
      · intro x hx
        obtain ⟨t, -, rfl⟩ := mem_image.1 hx
        exact hFm t
    · refine ⟨fun x => ξ fun j => if j ∈ act i J then
        (lv j).dec ((lv j).lab a) ((lv j).rel a a) (x j) else 0, ?_⟩
      funext t
      congr 1
      funext j
      unfold WI
      split_ifs with hj
      · simp only [hj, ite_true]; exact (lv j).lab_eq_dec a a _
      · rfl

/-! ### One level -/

/-- The keys which occur at level `j`. -/
noncomputable def keySet (j : ℕ) : Finset Key := by
  classical
  exact (range ((lv j).B * (lv j).Q (lv j).D)).image fun n : ℕ => (lv j).key (n : ℤ)

theorem key_mem {j : ℕ} (hj : 1000 ≤ j) (n : ℤ) : (lv j).key n ∈ keySet j := by
  classical
  have hok := lv_ok hj
  have hP : 0 < (lv j).B * (lv j).Q (lv j).D := Nat.mul_pos hok.B (Lv.Q_pos hok _)
  have hP' : (0 : ℤ) < (((lv j).B * (lv j).Q (lv j).D : ℕ) : ℤ) := by exact_mod_cast hP
  have a0 := Int.emod_nonneg n hP'.ne'
  have a1 := Int.emod_lt_of_pos n hP'
  unfold keySet
  refine mem_image.2 ⟨(n % (((lv j).B * (lv j).Q (lv j).D : ℕ) : ℤ)).toNat,
    mem_range.2 (by omega), ?_⟩
  rw [Int.toNat_of_nonneg a0]
  conv_rhs => rw [← Int.emod_add_mul_ediv n (((lv j).B * (lv j).Q (lv j).D : ℕ) : ℤ)]
  rw [Lv.key_period hok]

/-- Random assignments at level `j`; the bit is one exactly at the value zero. -/
abbrev Asg (j : ℕ) := ↥(keySet j) → Fin (2 ^ (2 * j))

open Classical in
/-- The sparse bit given by an assignment. -/
noncomputable def bit {j : ℕ} (ω : Asg j) (φ : Key) : ZMod 2 :=
  if h : φ ∈ keySet j then (if (ω ⟨φ, h⟩ : ℕ) = 0 then 1 else 0) else 0

theorem bit_ne {j : ℕ} (ω : Asg j) (φ : ↥(keySet j)) : bit ω φ ≠ 0 ↔ (ω φ : ℕ) = 0 := by
  unfold bit
  simp only [φ.2, dite_true]
  split_ifs with h <;> simp [h]

open Classical in
/-- Few assignments have many distinct positive keys on some progression. -/
theorem bad_one {j : ℕ} (hj : 1000 ≤ j) (S : Finset (Asg j))
    (hS : ∀ ω ∈ S, ∃ (a d : ℤ) (m : ℕ), m ≤ 2 ^ (160 * j) ∧
      2 ^ (40 * j - 150) + m / 2 ^ j < ((lv j).pos (bit ω) a d m).card) :
    S.card * 2 ^ (j + 3) ≤ Fintype.card (Asg j) := by
  have hok := lv_ok hj
  let T : ℕ → ℕ := fun m => 2 ^ (40 * j - 150) + m / 2 ^ j + 1
  let C : Set (Finset Key × ℕ) := {p | p.2 ≤ 2 ^ (160 * j) ∧ p.1.card ≤ p.2 ∧
    ∃ a d : ℤ, p.1 = Finset.univ.image ((lv j).kw a d p.2)}
  have hC : Bd C ((160 * j + 1) + ((al j + 4 * al (j + 1)) + (al j + 4 * al (j + 1)))) := by
    have h1 : Bd {m : ℕ | m < 2 ^ (160 * j) + 1} (160 * j + 1) := by
      refine Bd.nat_lt ?_
      rw [pow_succ]; have := Nat.one_le_two_pow (n := 160 * j); omega
    refine h1.bind (G := fun m => {p | ∃ w ∈ {w : Fin m → Key | ∃ a d : ℤ, w = (lv j).kw a d m},
      p = (Finset.univ.image w, m)}) ?_ ?_
    · intro m _
      exact (Lv.period_keys hok (lv_P hj).le).code _ (fun p hp => hp)
    · rintro ⟨Φ, m⟩ ⟨h2, -, a, d, h3⟩
      simp only at h2 h3
      exact ⟨m, Nat.lt_succ_of_le h2, _, ⟨a, d, rfl⟩, by rw [h3]⟩
  let B : Finset Key × ℕ → Finset (Asg j) := fun p => Finset.univ.filter fun ω =>
    T p.2 ≤ (((Finset.univ : Finset ↥(keySet j)).filter fun φ : ↥(keySet j) => (φ : Key) ∈ p.1).filter
      fun φ : ↥(keySet j) => (ω φ : ℕ) = 0).card
  have hcard : Fintype.card (Asg j) = (2 ^ (2 * j)) ^ Fintype.card ↥(keySet j) := by simp
  refine union_count (w := (j - 2) * 2 ^ (40 * j - 150)) (B := B) hC ?_ ?_ ?_
  · intro ω hω
    obtain ⟨a, d, m, hm, hc⟩ := hS ω hω
    refine ⟨(Finset.univ.image ((lv j).kw a d m), m), ⟨hm, ?_, a, d, rfl⟩, ?_⟩
    · exact card_image_le.trans (by simp)
    · refine mem_filter.2 ⟨mem_univ _, (Nat.succ_le_of_lt hc).trans ?_⟩
      have : (lv j).pos (bit ω) a d m ⊆ (((Finset.univ : Finset ↥(keySet j)).filter
          fun φ : ↥(keySet j) => (φ : Key) ∈ Finset.univ.image ((lv j).kw a d m)).filter
          fun φ => (ω φ : ℕ) = 0).image Subtype.val := by
        intro φ hφ
        unfold Lv.pos at hφ
        obtain ⟨h1, h2⟩ := mem_filter.1 hφ
        obtain ⟨t, -, rfl⟩ := mem_image.1 h1
        refine mem_image.2 ⟨⟨_, key_mem hj _⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, ?_⟩, rfl⟩
        exact (bit_ne ω ⟨_, key_mem hj _⟩).1 h2
      exact (card_le_card this).trans card_image_le
  · rintro ⟨Φ, m⟩ ⟨h1, h2, -⟩
    rw [hcard]
    have hpow : 2 ^ ((j - 2) * 2 ^ (40 * j - 150)) ≤ 2 ^ ((j - 2) * T m) := by
      apply pow_mono; gcongr
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    refine (Nat.mul_le_mul_left _ hpow).trans ?_
    refine count_many_zeros (m := m) (u := j - 2)
      (Finset.univ.filter fun φ : ↥(keySet j) => (φ : Key) ∈ Φ) ?_ (show 0 < T m from Nat.succ_pos _) ?_ (B (Φ, m)) ?_
    · refine le_trans ?_ h2
      rw [← card_image_of_injective _ Subtype.val_injective]
      apply card_le_card
      intro φ hφ
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hφ
      exact (mem_filter.1 hx).2
    · have e1 : m ≤ T m * 2 ^ j := by
        have := Nat.lt_div_mul_add (a := m) (Nat.two_pow_pos j)
        simp only [T]
        have h3 : 0 ≤ 2 ^ (40 * j - 150) * 2 ^ j := Nat.zero_le _
        nlinarith
      have e2 : 2 ^ (2 * j) = 2 ^ j * (4 * 2 ^ (j - 2)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
        exact pe (by omega)
      rw [e2]
      calc 3 * m * 2 ^ (j - 2) ≤ 4 * (T m * 2 ^ j) * 2 ^ (j - 2) := by gcongr; norm_num
        _ = _ := by ring
    · intro ω hω
      exact (mem_filter.1 hω).2
  · have h1 := al_five j
    have h2 : 10 * al (j + 1) ≤ (j - 3) * 2 ^ (40 * j - 150) := by
      unfold al
      have e : 40 * j - 150 = 10 + (40 * (j + 1) - 200) := by omega
      rw [e, pow_add]
      calc 10 * ((j + 1) * 2 ^ (40 * (j + 1) - 200)) =
          (10 * (j + 1)) * 2 ^ (40 * (j + 1) - 200) := by ring
        _ ≤ ((j - 3) * 2 ^ 10) * 2 ^ (40 * (j + 1) - 200) :=
            Nat.mul_le_mul_right _ (by norm_num; omega)
        _ = _ := by ring
    have h3 : 160 * j + 1 + (j + 3) ≤ 2 ^ (40 * j - 150) := by
      have := lin_small (c := 200) hj (by norm_num)
      have h4 : 2 ^ (2 * j) ≤ 2 ^ (40 * j - 150) := pow_mono (by omega)
      omega
    have h5 : (j - 2) * 2 ^ (40 * j - 150) =
        (j - 3) * 2 ^ (40 * j - 150) + 2 ^ (40 * j - 150) := by
      have : j - 2 = (j - 3) + 1 := by omega
      rw [this]; ring
    omega

/-- The progression has step in band `i`, a short return and few labels. -/
def FewCase (i J : ℕ) (a d : ℤ) : Prop :=
  ((2 ^ al i : ℕ) : ℤ) ≤ d ∧ d < ((2 ^ al (i + 1) : ℕ) : ℤ) ∧
  (∃ t₀ g : ℕ, 0 < g ∧ g ≤ 2 ^ (16 * i) ∧ t₀ + g < 2 ^ (40 * i) ∧
      WI (act i J) (a + ((t₀ + g : ℕ) : ℤ) * d) = WI (act i J) (a + (t₀ : ℤ) * d)) ∧
  ∃ F : Finset (ℕ → Lab), F.card ≤ 2 ^ (38 * i - 8) ∧
        ∀ t : Fin (2 ^ (40 * i)), WI (act i J) (a + ((t : ℕ) : ℤ) * d) ∈ F

/-- A short return makes all levels which are not small slow. -/
theorem short_active {i J : ℕ} {a d : ℤ} {t₀ g : ℕ} (hg : 0 < g) (hg' : g ≤ 2 ^ (16 * i))
    (hgk : t₀ + g < 2 ^ (40 * i))
    (hret : WI (act i J) (a + ((t₀ + g : ℕ) : ℤ) * d) = WI (act i J) (a + (t₀ : ℤ) * d)) :
    ∀ j ∈ act i J, 4 * i < 5 * j → (lv j).Short a d (2 ^ (40 * i)) := by
  intro j hj hij
  refine Lv.short_of_return (lv_ok (mem_act.1 hj).1.1) hg hgk
    (dvd_M hg (hg'.trans (pow_mono (by omega)))) ?_
  have := congrFun hret j
  simpa only [WI, hj, ite_true] using this

open Classical in
/-- Few assignments at level `i` give a constant word in the case of few labels. -/
theorem bad_two {i J : ℕ} (hi : 1000 ≤ i) (hiJ : i ≤ J) (b : ℕ → Key → ZMod 2)
    (S : Finset (Asg i))
    (hS : ∀ ω ∈ S, ∃ a d : ℤ, FewCase i J a d ∧ ∃ (ξ : (ℕ → Lab) → ZMod 2) (c : ZMod 2),
      ∀ t : Fin (2 ^ (40 * i)), ξ (WI (act i J) (a + ((t : ℕ) : ℤ) * d)) +
        (bit ω ((lv i).key (a + ((t : ℕ) : ℤ) * d)) +
          pert b ((act i J).erase i) (a + ((t : ℕ) : ℤ) * d)) = c) :
    S.card * 2 ^ (i + 3) ≤ Fintype.card (Asg i) := by
  have hok := lv_ok hi
  have hia : i ∈ act i J := mem_act.2 ⟨⟨hi, hiJ⟩, by omega⟩
  let k := 2 ^ (40 * i)
  let C : Set ((Fin k → Key) × (Fin k → ZMod 2)) := {p | ∃ a d : ℤ, FewCase i J a d ∧
    p.1 = (lv i).kw a d k ∧ ∃ (ξ : (ℕ → Lab) → ZMod 2) (c : ZMod 2),
      p.2 = fun t : Fin k => c - ξ (WI (act i J) (a + ((t : ℕ) : ℤ) * d)) -
          pert b ((act i J).erase i) (a + ((t : ℕ) : ℤ) * d)}
  have hC : Bd C ((2 ^ (38 * i - 77) + (2 ^ (6 * i + 23) + 2 ^ (38 * i - 8))) + 1) := by
    have h1 : Bd (Set.univ : Set (ZMod 2)) 1 := Bd.univ_of_card (by simp [ZMod.card]) _
    refine (((keyAll_bd J hi).prod (colorWords_bd J (2 ^ (38 * i - 8)) hi)).prod h1).code
      (fun p => (p.1.1 i, fun t => p.2 - p.1.2 t -
        ∑ j ∈ (act i J).erase i, b j (p.1.1 j t))) ?_
    rintro ⟨w, τ⟩ ⟨a, d, ⟨-, -, ⟨t₀, g, hg, hg', hgk, hret⟩, F, hF, hFm⟩, hw, ξ, c, hτ⟩
    simp only at hw hτ
    refine ⟨((fun j t => if j ∈ act i J then (lv j).key (a + ((t : ℕ) : ℤ) * d) else 0,
      fun t => ξ (WI (act i J) (a + ((t : ℕ) : ℤ) * d))), c),
      ⟨⟨⟨a, d, short_active hg hg' hgk hret, rfl⟩,
        a, d, t₀, g, hg, hgk, hret, ⟨F, hF, hFm⟩, ξ, rfl⟩, Set.mem_univ _⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · rw [hw]; funext t; simp only [hia, ite_true]; rfl
    · rw [hτ]; funext t
      simp only
      congr 1
      unfold pert
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_of_mem_erase hj, ite_true]
  let B : (Fin k → Key) × (Fin k → ZMod 2) → Finset (Asg i) := fun p =>
    Finset.univ.filter fun ω => ∀ t, bit ω (p.1 t) = p.2 t
  have hcard : Fintype.card (Asg i) = (2 ^ (2 * i)) ^ Fintype.card ↥(keySet i) := by simp
  refine union_count (w := 2 ^ (38 * i - 4)) (B := B) hC ?_ ?_ ?_
  · intro ω hω
    obtain ⟨a, d, hcase, ξ, c, h⟩ := hS ω hω
    refine ⟨((lv i).kw a d k, _), ⟨a, d, hcase, rfl, ξ, c, rfl⟩, ?_⟩
    refine mem_filter.2 ⟨mem_univ _, fun t => ?_⟩
    have := h t
    change bit ω ((lv i).key (a + ((t : ℕ) : ℤ) * d)) = _
    rw [← this]; ring
  · rintro ⟨w, τ⟩ ⟨a, d, ⟨hd1, hd2, -⟩, hw, -⟩
    simp only at hw
    rw [hcard]
    have hkm : ∀ t, w t ∈ keySet i := by intro t; rw [hw]; exact key_mem hi _
    refine count_pattern (by omega : 1 ≤ 2 * i)
      (Finset.univ.image fun t => (⟨w t, hkm t⟩ : ↥(keySet i))) ?_
      (fun φ => ∃ t, w t = φ ∧ τ t ≠ 0) (B (w, τ)) ?_
    · have hd0 : 0 ≤ d := le_trans (by positivity) hd1
      obtain ⟨d', rfl⟩ := Int.eq_ofNat_of_zero_le hd0
      have hd2' : d' < 2 ^ al (i + 1) := by exact_mod_cast hd2
      have h1 := Lv.many_keys hok a (d' : ℤ) (k := k) (by
        change 2 ^ (40 * i) ≤ 2 ^ (480 * i); exact pow_mono (by omega))
        (by rw [lv_A hi]; exact hd1) (by exact_mod_cast band_P hi hd2')
      have h2 : (Finset.univ.image ((lv i).kw a (d' : ℤ) k)).card ≤
          (Finset.univ.image fun t => (⟨w t, hkm t⟩ : ↥(keySet i))).card := by
        apply card_image_le_of_factor
        intro s t hst
        have := congrArg Subtype.val hst
        simp only at this
        rw [hw] at this; exact this
      have h3 : 2 ^ (38 * i - 4) * 2 ^ (2 * i) * 16 = k := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]
        exact pe (by omega)
      omega
    · intro ω hω φ hφ
      obtain ⟨t, -, rfl⟩ := mem_image.1 hφ
      have h : ∀ t, bit ω (w t) = τ t := (mem_filter.1 hω).2
      rw [← bit_ne ω ⟨w t, hkm t⟩]
      constructor
      · intro h1; exact ⟨t, rfl, by rw [← h t]; exact h1⟩
      · rintro ⟨t', h1, h2⟩
        rw [← h t'] at h2
        simp only at h1 h2 ⊢
        rwa [h1] at h2
  · have h1 : 2 ^ (38 * i - 4) = 16 * 2 ^ (38 * i - 8) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; exact pe (by omega)
    have h2 : 2 ^ (38 * i - 77) ≤ 2 ^ (38 * i - 8) := pow_mono (by omega)
    have h3 : 2 ^ (6 * i + 23) ≤ 2 ^ (38 * i - 8) := pow_mono (by omega)
    have h4 := lt_pow i
    have h5 : 2 ^ i ≤ 2 ^ (38 * i - 8) := pow_mono (by omega)
    omega

/-! ### All levels -/

/-- Bound for the number of distinct positive keys. -/
def SparseOne (J : ℕ) (b : ℕ → Key → ZMod 2) : Prop :=
  ∀ j ∈ lvls J, ∀ (a d : ℤ) (m : ℕ), m ≤ 2 ^ (160 * j) →
    ((lv j).pos (b j) a d m).card ≤ 2 ^ (40 * j - 150) + m / 2 ^ j

/-- No outer assignment gives a constant word in the case of few labels. -/
def SparseTwo (J : ℕ) (b : ℕ → Key → ZMod 2) : Prop :=
  ∀ i ∈ lvls J, ∀ a d : ℤ, FewCase i J a d → ∀ (ξ : (ℕ → Lab) → ZMod 2) (c : ZMod 2),
    ¬ ∀ t : Fin (2 ^ (40 * i)), ξ (WI (act i J) (a + ((t : ℕ) : ℤ) * d)) +
      pert b (act i J) (a + ((t : ℕ) : ℤ) * d) = c

theorem exists_sparse (J : ℕ) : ∃ b : ℕ → Key → ZMod 2, SparseOne J b ∧ SparseTwo J b := by
  classical
  let ι := ↥(lvls J)
  let Ω := ∀ j : ι, Asg j
  let bb : Ω → ℕ → Key → ZMod 2 := fun x j => if h : j ∈ lvls J then bit (x ⟨j, h⟩) else 0
  let B1 : ℕ → Finset Ω := fun j => Finset.univ.filter fun x => ∃ (a d : ℤ) (m : ℕ),
    m ≤ 2 ^ (160 * j) ∧ 2 ^ (40 * j - 150) + m / 2 ^ j < ((lv j).pos (bb x j) a d m).card
  let B2 : ℕ → Finset Ω := fun i => Finset.univ.filter fun x => ∃ a d : ℤ, FewCase i J a d ∧
    ∃ (ξ : (ℕ → Lab) → ZMod 2) (c : ZMod 2), ∀ t : Fin (2 ^ (40 * i)),
      ξ (WI (act i J) (a + ((t : ℕ) : ℤ) * d)) + pert (bb x) (act i J) (a + ((t : ℕ) : ℤ) * d) = c
  have hself : ∀ (x : Ω) (j : ℕ) (h : j ∈ lvls J) (ω : Asg j),
      bb (Function.update x ⟨j, h⟩ ω) j = bit ω := by
    intro x j h ω
    simp only [bb, h, dite_true, Function.update_self]
  have hother : ∀ (x : Ω) (j : ℕ) (h : j ∈ lvls J) (ω : Asg j) (j' : ℕ), j' ≠ j →
      bb (Function.update x ⟨j, h⟩ ω) j' = bb x j' := by
    intro x j h ω j' hne
    simp only [bb]
    split_ifs with h'
    · rw [Function.update_of_ne]
      intro e; exact hne (congrArg Subtype.val e)
    · rfl
  have hB : ∀ j ∈ lvls J, (B1 j ∪ B2 j).card * 2 ^ (j + 2) ≤ Fintype.card Ω := by
    intro j hj
    have hj1 := (mem_lvls.1 hj).1
    have h1 : (B1 j).card * 2 ^ (j + 3) ≤ Fintype.card Ω := by
      refine count_fibers (⟨j, hj⟩ : ι) (B1 j) _ fun x => ?_
      refine bad_one hj1 _ ?_
      intro ω hω
      simp only [B1, mem_filter, mem_univ, true_and] at hω
      obtain ⟨a, d, m, h1, h2⟩ := hω
      rw [hself] at h2
      exact ⟨a, d, m, h1, h2⟩
    have h2 : (B2 j).card * 2 ^ (j + 3) ≤ Fintype.card Ω := by
      refine count_fibers (⟨j, hj⟩ : ι) (B2 j) _ fun x => ?_
      refine bad_two hj1 (mem_lvls.1 hj).2 (bb x) _ ?_
      intro ω hω
      simp only [B2, mem_filter, mem_univ, true_and] at hω
      obtain ⟨a, d, h1, ξ, c, h2⟩ := hω
      refine ⟨a, d, h1, ξ, c, fun t => ?_⟩
      rw [← h2 t]
      congr 1
      have hja : j ∈ act j J := mem_act.2 ⟨mem_lvls.1 hj, by omega⟩
      unfold pert
      rw [← add_sum_erase _ _ hja, hself]
      congr 1
      refine sum_congr rfl fun j' hj' => ?_
      rw [hother _ _ _ _ _ (ne_of_mem_erase hj')]
    have h3 := card_union_le (B1 j) (B2 j)
    have e : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by rw [pow_succ]; ring
    rw [e] at h1 h2
    generalize 2 ^ (j + 2) = X at *
    nlinarith
  obtain ⟨x, hx⟩ := exists_avoiding (lvls J) (fun j => B1 j ∪ B2 j) hB
  refine ⟨bb x, ?_, ?_⟩
  · intro j hj a d m hm
    by_contra hcon
    refine hx j hj (mem_union_left _ ?_)
    simp only [B1, mem_filter, mem_univ, true_and]
    exact ⟨a, d, m, hm, not_le.1 hcon⟩
  · intro i hi a d hcase ξ c h
    refine hx i hi (mem_union_right _ ?_)
    simp only [B2, mem_filter, mem_univ, true_and]
    exact ⟨a, d, hcase, ξ, c, h⟩

end Erdos187Cohen
