import Conjectures.Erdos1188CoveringSystems.Toolkit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# The construction of Sections 2, 5 and 6 for fixed data

A `Data x` record collects the objects chosen in the written proof for one
value of `x`: the threshold `y`, the modulus `W`, the selector primes `q₀`
(group number) and `q i` (blocks of the word), the rough primes `R` with row
counts `a p` and binary rows `ρ p j`, the main moduli `μ g w` indexed by a
group `g < G` and a word `w`, their decompositions `μ g w = s · ∏ P`, the key
(largest) prime, and a supply `Dv` of divisors of `W` for the auxiliary
classes, together with the size conditions used in the proof.

From such data we build, for every choice of a permutation of the words in
each group, an explicit family of congruences (the `W`-enforcing classes,
the auxiliary classes forbidding inconsistent residues modulo one or two
primes, and the assigned main classes), show that it covers `ℤ`, that every
assigned class has a private integer, and that different choices differ at
some assigned class.  The generic counting principle then gives
`(M!)^G ≤ F x` and `G M ≤ k x`, with `M` the number of words.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset

/-- Words: `J` blocks of `b` bits. -/
abbrev Words (J b : ℕ) : Type := Fin J → Fin b → ZMod 2

/-- The standard dot product over `𝔽₂`. -/
def dot {b : ℕ} (u v : Fin b → ZMod 2) : ZMod 2 := ∑ k, u k * v k

/-- Binary code of a vector. -/
def codeB {b : ℕ} (v : Fin b → ZMod 2) : ℕ := (finFunctionFinEquiv v).val

theorem codeB_lt {b : ℕ} (v : Fin b → ZMod 2) : codeB v < 2 ^ b := (finFunctionFinEquiv v).isLt

theorem codeB_inj {b : ℕ} {v v' : Fin b → ZMod 2} (h : codeB v = codeB v') : v = v' :=
  finFunctionFinEquiv.injective (Fin.ext h)

/-- Binary code of a tuple of `J` vectors of length `a`. -/
def codeRows {J a : ℕ} (w : Fin J → Fin a → ZMod 2) : ℕ :=
  (finFunctionFinEquiv (fun i => finFunctionFinEquiv (w i))).val

theorem codeRows_lt {J a : ℕ} (w : Fin J → Fin a → ZMod 2) : codeRows w < 2 ^ (a * J) := by
  have := (finFunctionFinEquiv (fun i => finFunctionFinEquiv (w i))).isLt
  rw [pow_mul]; exact this

theorem codeRows_inj {J a : ℕ} {w w' : Fin J → Fin a → ZMod 2} (h : codeRows w = codeRows w') :
    w = w' := by
  have h1 := finFunctionFinEquiv.injective (Fin.ext h)
  funext i
  exact finFunctionFinEquiv.injective (congrFun h1 i)

/-- The data of the construction for one value of `x`. -/
structure Data (x : ℕ) where
  y : ℕ
  Ts : ℕ
  b : ℕ
  J : ℕ
  G : ℕ
  L : ℕ
  Dmax : ℕ
  Tdiv : ℕ
  q0 : ℕ
  q : Fin J → ℕ
  R : Finset ℕ
  a : ℕ → ℕ
  ρ : ℕ → ℕ → Fin b → ZMod 2
  μ : Fin G → Words J b → ℕ
  s : ℕ → ℕ
  P : ℕ → Finset ℕ
  key : ℕ → ℕ
  Dv : Finset ℕ
  hyTs : y ≤ Ts
  hq0 : q0.Prime
  hq0y : y < q0
  hq : ∀ i, (q i).Prime ∧ y < q i ∧ q i ≠ q0 ∧ 2 ^ b ≤ q i
  hqinj : Function.Injective q
  hR : ∀ p ∈ R, p.Prime ∧ y < p ∧ p ≠ q0 ∧ ∀ i, p ≠ q i
  ha : ∀ p ∈ R, 2 ^ (1 + a p * J) ≤ p
  hG : G < q0
  hμinj : ∀ g w g' w', μ g w = μ g' w' → g = g' ∧ w = w'
  hdecomp : ∀ g w, μ g w = s (μ g w) * ∏ p ∈ P (μ g w), p
  hsW : ∀ g w, s (μ g w) ∣ W y Ts
  hPR : ∀ g w, P (μ g w) ⊆ R
  hkey : ∀ g w, key (μ g w) ∈ P (μ g w)
  hkeysep : ∀ g w g' w', key (μ g w) = key (μ g' w') → g = g'
  hrows : ∀ g w, ∀ v v' : Fin b → ZMod 2,
    (∀ p ∈ P (μ g w), ∀ j < a p, dot (ρ p j) v = dot (ρ p j) v') → v = v'
  hμL : ∀ g w, L ≤ μ g w
  hμx : ∀ g w, μ g w ≤ x
  hDv : ∀ d ∈ Dv, d ∣ W y Ts
  hDvle : ∀ d ∈ Dv, d ≤ Tdiv
  hDvcard : Dmax ≤ Dv.card
  hauxL : Dmax * Tdiv < L
  hWL : Ts * y < L
  hL2 : 2 ≤ L
  hLx : L ≤ x
  hDq0 : q0 ≤ Dmax
  hDq : ∀ i, q i ≤ Dmax
  hDp0 : ∀ p ∈ R, p * q0 ≤ Dmax
  hDpq : ∀ p ∈ R, ∀ i, p * q i ≤ Dmax

namespace Data

variable {x : ℕ} (D : Data x)

/-- Labels: a group number and a word. -/
abbrev Lab : Type := Fin D.G × Words D.J D.b

/-- The linear map `A_p`. -/
def A (p : ℕ) (v : Fin D.b → ZMod 2) : Fin (D.a p) → ZMod 2 := fun j => dot (D.ρ p j.val) v

open Classical in
/-- The group bit `e_p(g)`. -/
noncomputable def bit (p : ℕ) (g : Fin D.G) : ℕ := if ∃ w, D.key (D.μ g w) = p then 1 else 0

theorem bit_le (p : ℕ) (g : Fin D.G) : D.bit p g ≤ 1 := by
  unfold bit; split_ifs <;> omega

/-- The prescribed residue of label `ℓ` modulo the prime `p`. -/
noncomputable def resAt (ℓ : D.Lab) (p : ℕ) : ℕ :=
  if p = D.q0 then ℓ.1.val
  else if h : ∃ i, D.q i = p then codeB (ℓ.2 (Classical.choose h))
  else D.bit p ℓ.1 + 2 * codeRows (fun i => D.A p (ℓ.2 i))

theorem resAt_q0 (ℓ : D.Lab) : D.resAt ℓ D.q0 = ℓ.1.val := by simp [resAt]

theorem resAt_q (ℓ : D.Lab) (i : Fin D.J) : D.resAt ℓ (D.q i) = codeB (ℓ.2 i) := by
  have h : ∃ i', D.q i' = D.q i := ⟨i, rfl⟩
  have hne := (D.hq i).2.2.1
  unfold resAt
  rw [ifNeg hne, difPos h, D.hqinj (Classical.choose_spec h)]

theorem resAt_R (ℓ : D.Lab) {p : ℕ} (hp : p ∈ D.R) :
    D.resAt ℓ p = D.bit p ℓ.1 + 2 * codeRows (fun i => D.A p (ℓ.2 i)) := by
  obtain ⟨-, -, hpq0, hpq⟩ := D.hR p hp
  unfold resAt
  rw [ifNeg hpq0]
  split_ifs with hh
  · obtain ⟨i, hi⟩ := hh; exact absurd hi.symm (hpq i)
  · rfl

/-- All primes carrying prescriptions. -/
def Pset : Finset ℕ := insert D.q0 (univ.image D.q ∪ D.R)

theorem mem_Pset {p : ℕ} : p ∈ D.Pset ↔ p = D.q0 ∨ (∃ i, D.q i = p) ∨ p ∈ D.R := by
  simp [Pset]

theorem Pset_prime {p : ℕ} (hp : p ∈ D.Pset) : p.Prime ∧ D.y < p := by
  rcases D.mem_Pset.1 hp with rfl | ⟨i, rfl⟩ | h
  · exact ⟨D.hq0, D.hq0y⟩
  · exact ⟨(D.hq i).1, (D.hq i).2.1⟩
  · exact ⟨(D.hR p h).1, (D.hR p h).2.1⟩

theorem resAt_lt (ℓ : D.Lab) {p : ℕ} (hp : p ∈ D.Pset) : D.resAt ℓ p < p := by
  rcases D.mem_Pset.1 hp with rfl | ⟨i, rfl⟩ | h
  · rw [resAt_q0]; exact ℓ.1.isLt.trans D.hG
  · rw [resAt_q]; exact (codeB_lt _).trans_le (D.hq i).2.2.2
  · rw [D.resAt_R ℓ h]
    have h1 := D.bit_le p ℓ.1
    have h2 := codeRows_lt (fun i => D.A p (ℓ.2 i))
    have h3 := D.ha p h
    rw [pow_add, pow_one] at h3
    omega

/-- The integers carrying label `ℓ`. -/
def InU (ℓ : D.Lab) (z : ℤ) : Prop :=
  (W D.y D.Ts : ℤ) ∣ z ∧ ∀ p ∈ D.Pset, z ≡ D.resAt ℓ p [ZMOD p]

theorem InU_unique {ℓ ℓ' : D.Lab} {z : ℤ} (h : D.InU ℓ z) (h' : D.InU ℓ' z) : ℓ = ℓ' := by
  have hq0 : D.q0 ∈ D.Pset := D.mem_Pset.2 (Or.inl rfl)
  have h1 := h.2 _ hq0
  have h1' := h'.2 _ hq0
  rw [resAt_q0] at h1 h1'
  have hg : ℓ.1 = ℓ'.1 := Fin.ext (modEq_unique (ℓ.1.isLt.trans D.hG) (ℓ'.1.isLt.trans D.hG) h1 h1')
  have ht : ℓ.2 = ℓ'.2 := by
    funext i
    have hqi : D.q i ∈ D.Pset := D.mem_Pset.2 (Or.inr (Or.inl ⟨i, rfl⟩))
    have h2 := h.2 _ hqi
    have h2' := h'.2 _ hqi
    rw [resAt_q] at h2 h2'
    exact codeB_inj (modEq_unique ((codeB_lt _).trans_le (D.hq i).2.2.2)
      ((codeB_lt _).trans_le (D.hq i).2.2.2) h2 h2')
  exact Prod.ext hg ht

theorem W_not_mem_Pset : W D.y D.Ts ∉ D.Pset := by
  intro h
  obtain ⟨hp, hpy⟩ := D.Pset_prime h
  have := prime_le_of_dvd_W (y := D.y) (Ts := D.Ts) hp dvd_rfl
  omega

theorem InU_nonempty (ℓ : D.Lab) : ∃ z, D.InU ℓ z := by
  classical
  let I := insert (W D.y D.Ts) D.Pset
  have hcop : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (id i).Coprime (id j) := by
    intro i hi j hj hij
    rcases mem_insert.1 hi with rfl | hi <;> rcases mem_insert.1 hj with rfl | hj
    · exact absurd rfl hij
    · exact (coprime_of_dvd_W (D.Pset_prime hj).1 (D.Pset_prime hj).2 dvd_rfl).symm
    · exact coprime_of_dvd_W (D.Pset_prime hi).1 (D.Pset_prime hi).2 dvd_rfl
    · exact (Nat.coprime_primes (D.Pset_prime hi).1 (D.Pset_prime hj).1).2 hij
  obtain ⟨r, hr⟩ := crt_finset I id (fun p => if p = W D.y D.Ts then 0 else (D.resAt ℓ p : ℤ)) hcop
  have hall := (hr r).1 (Int.ModEq.refl r)
  refine ⟨r, ?_, ?_⟩
  · have := hall (W D.y D.Ts) (mem_insert_self _ _)
    exact Int.modEq_zero_iff_dvd.1 (by simpa using this)
  · intro p hp
    have := hall p (mem_insert_of_mem hp)
    have hne : p ≠ W D.y D.Ts := fun h => D.W_not_mem_Pset (h ▸ hp)
    simpa [id, hne] using this

/-! ### Local consistency checks -/

/-- The sets of one or two primes on which consistency is imposed. -/
def Γs : Finset (Finset ℕ) :=
  insert {D.q0} ((univ.image fun i => ({D.q i} : Finset ℕ)) ∪
    (D.R.image fun p => ({p, D.q0} : Finset ℕ)) ∪
    ((D.R ×ˢ (univ : Finset (Fin D.J))).image fun pi => ({pi.1, D.q pi.2} : Finset ℕ)))

theorem mem_Γs {Γ : Finset ℕ} : Γ ∈ D.Γs ↔ Γ = {D.q0} ∨ (∃ i, Γ = {D.q i}) ∨
    (∃ p ∈ D.R, Γ = {p, D.q0}) ∨ (∃ p ∈ D.R, ∃ i, Γ = {p, D.q i}) := by
  simp only [Γs, mem_insert, mem_union, mem_image, mem_univ, true_and, mem_product]
  constructor
  · rintro (h | ((⟨i, hi⟩ | ⟨p, hp, h⟩) | ⟨⟨p, i⟩, ⟨hp, -⟩, h⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, hi.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, hp, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, hp, i, h.symm⟩))
  · rintro (h | ⟨i, hi⟩ | ⟨p, hp, h⟩ | ⟨p, hp, i, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl ⟨i, hi.symm⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨p, hp, h.symm⟩))
    · exact Or.inr (Or.inr ⟨⟨p, i⟩, ⟨hp, trivial⟩, h.symm⟩)

theorem Γs_sub {Γ : Finset ℕ} (h : Γ ∈ D.Γs) : Γ ⊆ D.Pset := by
  intro p hp
  rcases D.mem_Γs.1 h with rfl | ⟨i, rfl⟩ | ⟨p', hp', rfl⟩ | ⟨p', hp', i, rfl⟩
  · rw [mem_singleton.1 hp]; exact D.mem_Pset.2 (Or.inl rfl)
  · rw [mem_singleton.1 hp]; exact D.mem_Pset.2 (Or.inr (Or.inl ⟨i, rfl⟩))
  · rcases mem_insert.1 hp with rfl | hp
    · exact D.mem_Pset.2 (Or.inr (Or.inr hp'))
    · rw [mem_singleton.1 hp]; exact D.mem_Pset.2 (Or.inl rfl)
  · rcases mem_insert.1 hp with rfl | hp
    · exact D.mem_Pset.2 (Or.inr (Or.inr hp'))
    · rw [mem_singleton.1 hp]; exact D.mem_Pset.2 (Or.inr (Or.inl ⟨i, rfl⟩))

theorem Γs_nonempty {Γ : Finset ℕ} (h : Γ ∈ D.Γs) : Γ.Nonempty := by
  rcases D.mem_Γs.1 h with rfl | ⟨i, rfl⟩ | ⟨p', hp', rfl⟩ | ⟨p', hp', i, rfl⟩ <;> simp

theorem Γs_prod_le {Γ : Finset ℕ} (h : Γ ∈ D.Γs) : ∏ p ∈ Γ, p ≤ D.Dmax := by
  rcases D.mem_Γs.1 h with rfl | ⟨i, rfl⟩ | ⟨p', hp', rfl⟩ | ⟨p', hp', i, rfl⟩
  · simpa using D.hDq0
  · simpa using D.hDq i
  · rw [prod_insert (by simpa using (D.hR p' hp').2.2.1), prod_singleton]; exact D.hDp0 p' hp'
  · rw [prod_insert (by simpa using (D.hR p' hp').2.2.2 i), prod_singleton]
    exact D.hDpq p' hp' i

theorem Γs_prime {Γ : Finset ℕ} (h : Γ ∈ D.Γs) : ∀ p ∈ Γ, p.Prime ∧ D.y < p :=
  fun _ hp => D.Pset_prime (D.Γs_sub h hp)

/-- The residue `z` is consistent on the primes of `Γ`. -/
def allowed (Γ : Finset ℕ) (z : ℤ) : Prop := ∃ ℓ : D.Lab, ∀ p ∈ Γ, z ≡ D.resAt ℓ p [ZMOD p]

theorem allowed_congr {Γ : Finset ℕ} {z c : ℤ} (h : z ≡ c [ZMOD ((∏ p ∈ Γ, p : ℕ) : ℤ)]) :
    D.allowed Γ z ↔ D.allowed Γ c := by
  have hp : ∀ p ∈ Γ, z ≡ c [ZMOD p] := fun p hp =>
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (dvd_prod_of_mem _ hp)) h
  constructor
  · rintro ⟨ℓ, hℓ⟩; exact ⟨ℓ, fun p h' => (hp p h').symm.trans (hℓ p h')⟩
  · rintro ⟨ℓ, hℓ⟩; exact ⟨ℓ, fun p h' => (hp p h').trans (hℓ p h')⟩

theorem mem_Γs_q0 : ({D.q0} : Finset ℕ) ∈ D.Γs := D.mem_Γs.2 (Or.inl rfl)
theorem mem_Γs_q (i : Fin D.J) : ({D.q i} : Finset ℕ) ∈ D.Γs :=
  D.mem_Γs.2 (Or.inr (Or.inl ⟨i, rfl⟩))
theorem mem_Γs_pq0 {p : ℕ} (hp : p ∈ D.R) : ({p, D.q0} : Finset ℕ) ∈ D.Γs :=
  D.mem_Γs.2 (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))
theorem mem_Γs_pq {p : ℕ} (hp : p ∈ D.R) (i : Fin D.J) : ({p, D.q i} : Finset ℕ) ∈ D.Γs :=
  D.mem_Γs.2 (Or.inr (Or.inr (Or.inr ⟨p, hp, i, rfl⟩)))

/-- Local consistency on all the pairs implies a global label. -/
theorem local_global {z : ℤ} (hW : (W D.y D.Ts : ℤ) ∣ z)
    (hall : ∀ Γ ∈ D.Γs, D.allowed Γ z) : ∃ ℓ, D.InU ℓ z := by
  classical
  obtain ⟨ℓ0, h0⟩ := hall _ D.mem_Γs_q0
  have hq0' := h0 D.q0 (mem_singleton_self _)
  have hi : ∀ i, ∃ ℓi : D.Lab, z ≡ D.resAt ℓi (D.q i) [ZMOD D.q i] := fun i => by
    obtain ⟨ℓi, hi⟩ := hall _ (D.mem_Γs_q i)
    exact ⟨ℓi, hi _ (mem_singleton_self _)⟩
  choose ℓs hℓs using hi
  let ℓ : D.Lab := (ℓ0.1, fun i => (ℓs i).2 i)
  refine ⟨ℓ, hW, ?_⟩
  intro p hp
  rcases D.mem_Pset.1 hp with rfl | ⟨i, rfl⟩ | hpR
  · rw [resAt_q0]; rw [resAt_q0] at hq0'; exact hq0'
  · rw [resAt_q]; have := hℓs i; rw [resAt_q] at this; exact this
  · obtain ⟨ℓ1, h1⟩ := hall _ (D.mem_Γs_pq0 hpR)
    have h1p := h1 p (by simp)
    have h1q := h1 D.q0 (by simp)
    have hg : ℓ1.1 = ℓ0.1 := by
      rw [resAt_q0] at h1q hq0'
      exact Fin.ext (modEq_unique (ℓ1.1.isLt.trans D.hG) (ℓ0.1.isLt.trans D.hG) h1q hq0')
    have hblk : ∀ i, D.A p (ℓ1.2 i) = D.A p ((ℓs i).2 i) := by
      intro i
      obtain ⟨ℓ2, h2⟩ := hall _ (D.mem_Γs_pq hpR i)
      have h2p := h2 p (by simp)
      have h2q := h2 (D.q i) (by simp)
      have ht : ℓ2.2 i = (ℓs i).2 i := by
        have := hℓs i
        rw [resAt_q] at h2q this
        exact codeB_inj (modEq_unique ((codeB_lt _).trans_le (D.hq i).2.2.2)
          ((codeB_lt _).trans_le (D.hq i).2.2.2) h2q this)
      have heq : D.resAt ℓ1 p = D.resAt ℓ2 p :=
        modEq_unique (D.resAt_lt ℓ1 hp) (D.resAt_lt ℓ2 hp) h1p h2p
      rw [D.resAt_R ℓ1 hpR, D.resAt_R ℓ2 hpR] at heq
      have hb1 := D.bit_le p ℓ1.1
      have hb2 := D.bit_le p ℓ2.1
      have hc : codeRows (fun i => D.A p (ℓ1.2 i)) = codeRows (fun i => D.A p (ℓ2.2 i)) := by
        omega
      have := congrFun (codeRows_inj hc) i
      rw [this, ht]
    have : D.resAt ℓ1 p = D.resAt ℓ p := by
      rw [D.resAt_R ℓ1 hpR, D.resAt_R ℓ hpR, hg]
      congr 2
      congr 1
      funext i
      exact hblk i
    rw [← this]
    exact h1p

/-! ### Main classes -/

/-- The class assigned to the main modulus `n` with label `ℓ`. -/
def mainClass (n : ℕ) (ℓ : D.Lab) (z : ℤ) : Prop :=
  (D.s n : ℤ) ∣ z ∧ ∀ p ∈ D.P n, z ≡ D.resAt ℓ p [ZMOD p]

theorem crt_main {n s0 : ℕ} {P0 : Finset ℕ} (hn : n = s0 * ∏ p ∈ P0, p)
    (hs : s0 ∣ W D.y D.Ts) (hP : P0 ⊆ D.R) (c : ℕ → ℤ) :
    ∃ r : ℤ, ∀ z, z ≡ r [ZMOD (n : ℤ)] ↔ (s0 : ℤ) ∣ z ∧ ∀ p ∈ P0, z ≡ c p [ZMOD p] := by
  subst hn
  have hPp : ∀ p ∈ P0, p.Prime ∧ D.y < p := fun p hp =>
    ⟨(D.hR p (hP hp)).1, (D.hR p (hP hp)).2.1⟩
  obtain ⟨r1, hr1⟩ := crt_finset P0 id c (fun i hi j hj hij =>
    (Nat.coprime_primes (hPp i hi).1 (hPp j hj).1).2 hij)
  have hcop : s0.Coprime (∏ p ∈ P0, p) := (coprime_prod_of_dvd_W P0 hPp hs).symm
  obtain ⟨r, hr⟩ := crt2 hcop 0 r1
  refine ⟨r, fun z => ?_⟩
  rw [hr, Int.modEq_zero_iff_dvd]
  simp only [id] at hr1
  rw [hr1]

open Classical in
/-- A residue representing `mainClass n ℓ`. -/
noncomputable def resM (n : ℕ) (ℓ : D.Lab) : ℤ :=
  if h : ∃ r : ℤ, ∀ z, z ≡ r [ZMOD (n : ℤ)] ↔ D.mainClass n ℓ z then Classical.choose h else 0

theorem resM_spec (g : Fin D.G) (w : Words D.J D.b) (ℓ : D.Lab) (z : ℤ) :
    z ≡ D.resM (D.μ g w) ℓ [ZMOD (D.μ g w : ℤ)] ↔ D.mainClass (D.μ g w) ℓ z := by
  classical
  have hex : ∃ r : ℤ, ∀ z, z ≡ r [ZMOD (D.μ g w : ℤ)] ↔ D.mainClass (D.μ g w) ℓ z :=
    D.crt_main (D.hdecomp g w) (D.hsW g w) (D.hPR g w) _
  unfold resM
  rw [difPos hex]
  exact Classical.choose_spec hex z

theorem mainClass_of_InU (g : Fin D.G) (w : Words D.J D.b) {ℓ : D.Lab} {z : ℤ}
    (h : D.InU ℓ z) : D.mainClass (D.μ g w) ℓ z := by
  refine ⟨(Int.natCast_dvd_natCast.2 (D.hsW g w)).trans h.1, fun p hp => h.2 p ?_⟩
  exact D.mem_Pset.2 (Or.inr (Or.inr (D.hPR g w hp)))

theorem eq_of_InU_mainClass (g : Fin D.G) (w : Words D.J D.b) (t : Words D.J D.b)
    {ℓ' : D.Lab} {z : ℤ} (h : D.InU ℓ' z) (hm : D.mainClass (D.μ g w) (g, t) z) :
    ℓ' = (g, t) := by
  classical
  have hres : ∀ p ∈ D.P (D.μ g w), D.resAt ℓ' p = D.resAt (g, t) p := by
    intro p hp
    have hpP : p ∈ D.Pset := D.mem_Pset.2 (Or.inr (Or.inr (D.hPR g w hp)))
    exact modEq_unique (D.resAt_lt _ hpP) (D.resAt_lt _ hpP) (h.2 p hpP) (hm.2 p hp)
  have hsplit : ∀ p ∈ D.P (D.μ g w), D.bit p ℓ'.1 = D.bit p g ∧
      ∀ i, D.A p (ℓ'.2 i) = D.A p (t i) := by
    intro p hp
    have := hres p hp
    rw [D.resAt_R _ (D.hPR g w hp), D.resAt_R _ (D.hPR g w hp)] at this
    have hb1 := D.bit_le p ℓ'.1
    have hb2 := D.bit_le p g
    have hb : D.bit p ℓ'.1 = D.bit p g := by
      simp only at this; omega
    refine ⟨hb, fun i => ?_⟩
    have hc : codeRows (fun i => D.A p (ℓ'.2 i)) = codeRows (fun i => D.A p (t i)) := by
      simp only at this; omega
    exact congrFun (codeRows_inj hc) i
  have hkey := D.hkey g w
  have hbit1 : D.bit (D.key (D.μ g w)) g = 1 := by
    unfold bit; rw [ifPos ⟨w, rfl⟩]
  have hg : ℓ'.1 = g := by
    have h1 := (hsplit _ hkey).1
    rw [hbit1] at h1
    unfold bit at h1
    split_ifs at h1 with hh
    obtain ⟨w', hw'⟩ := hh
    exact D.hkeysep _ _ _ _ hw'
  have ht : ℓ'.2 = t := by
    funext i
    apply D.hrows g w
    intro p hp j hj
    have := congrFun ((hsplit p hp).2 i) ⟨j, hj⟩
    exact this
  exact Prod.ext hg ht

/-! ### Auxiliary classes -/

/-- Forbidden residues modulo `∏ Γ`. -/
noncomputable def Forb (Γ : Finset ℕ) : Finset ℕ := by
  classical
  exact (range (∏ p ∈ Γ, p)).filter (fun c => ¬ D.allowed Γ (c : ℤ))

theorem mem_Forb {Γ : Finset ℕ} {c : ℕ} :
    c ∈ D.Forb Γ ↔ c < ∏ p ∈ Γ, p ∧ ¬ D.allowed Γ (c : ℤ) := by
  classical
  unfold Forb; simp

/-- The `c`-th smallest element of the divisor supply. -/
noncomputable def δ (c : ℕ) : ℕ :=
  if h : c < D.Dv.card then D.Dv.orderEmbOfFin rfl ⟨c, h⟩ else 1

theorem δ_mem {c : ℕ} (h : c < D.Dv.card) : D.δ c ∈ D.Dv := by
  unfold δ; rw [difPos h]; exact Finset.orderEmbOfFin_mem _ _ _

theorem δ_inj {c c' : ℕ} (h : c < D.Dv.card) (h' : c' < D.Dv.card) (he : D.δ c = D.δ c') :
    c = c' := by
  unfold δ at he
  rw [difPos h, difPos h'] at he
  have := (D.Dv.orderEmbOfFin rfl).injective he
  exact congrArg Fin.val this

/-- Auxiliary indices `(Γ, c)`. -/
noncomputable def IA : Finset (Finset ℕ × ℕ) :=
  D.Γs.biUnion fun Γ => (D.Forb Γ).image fun c => (Γ, c)

theorem mem_IA {i : Finset ℕ × ℕ} : i ∈ D.IA ↔ i.1 ∈ D.Γs ∧ i.2 ∈ D.Forb i.1 := by
  obtain ⟨Γ, c⟩ := i
  simp only [IA, mem_biUnion, mem_image]
  constructor
  · rintro ⟨Γ', hΓ', c', hc', h⟩
    cases h
    exact ⟨hΓ', hc'⟩
  · rintro ⟨h1, h2⟩; exact ⟨Γ, h1, c, h2, rfl⟩

theorem IA_lt {i : Finset ℕ × ℕ} (hi : i ∈ D.IA) : i.2 < D.Dv.card := by
  obtain ⟨h1, h2⟩ := D.mem_IA.1 hi
  have := (D.mem_Forb.1 h2).1
  have := D.Γs_prod_le h1
  have := D.hDvcard
  omega

theorem IA_δ_dvd {i : Finset ℕ × ℕ} (hi : i ∈ D.IA) : D.δ i.2 ∣ W D.y D.Ts :=
  D.hDv _ (D.δ_mem (D.IA_lt hi))

/-- The auxiliary modulus `(∏ Γ) · δ c`. -/
noncomputable def modA (i : Finset ℕ × ℕ) : ℕ := (∏ p ∈ i.1, p) * D.δ i.2

/-- The auxiliary class: `z ≡ c (mod ∏ Γ)` and `δ c ∣ z`. -/
def InA (i : Finset ℕ × ℕ) (z : ℤ) : Prop :=
  z ≡ (i.2 : ℤ) [ZMOD ((∏ p ∈ i.1, p : ℕ) : ℤ)] ∧ (D.δ i.2 : ℤ) ∣ z

open Classical in
noncomputable def resA (i : Finset ℕ × ℕ) : ℤ :=
  if h : (∏ p ∈ i.1, p).Coprime (D.δ i.2) then Classical.choose (crt2 h (i.2 : ℤ) 0) else 0

theorem resA_spec {i : Finset ℕ × ℕ} (hi : i ∈ D.IA) (z : ℤ) :
    z ≡ D.resA i [ZMOD (D.modA i : ℤ)] ↔ D.InA i z := by
  have h : (∏ p ∈ i.1, p).Coprime (D.δ i.2) :=
    coprime_prod_of_dvd_W _ (D.Γs_prime (D.mem_IA.1 hi).1) (D.IA_δ_dvd hi)
  unfold resA
  rw [difPos h]
  have := Classical.choose_spec (crt2 h (i.2 : ℤ) 0) z
  unfold modA InA
  rw [this, Int.modEq_zero_iff_dvd]

theorem not_InU_of_InA {i : Finset ℕ × ℕ} (hi : i ∈ D.IA) {z : ℤ} (hz : D.InA i z)
    (ℓ : D.Lab) : ¬ D.InU ℓ z := by
  intro hU
  obtain ⟨h1, h2⟩ := D.mem_IA.1 hi
  have hall : D.allowed i.1 z := ⟨ℓ, fun p hp => hU.2 p (D.Γs_sub h1 hp)⟩
  exact (D.mem_Forb.1 h2).2 ((D.allowed_congr hz.1).1 hall)

theorem exists_InA {z : ℤ} (hW : (W D.y D.Ts : ℤ) ∣ z) (hU : ∀ ℓ, ¬ D.InU ℓ z) :
    ∃ i ∈ D.IA, D.InA i z := by
  have : ¬ ∀ Γ ∈ D.Γs, D.allowed Γ z := by
    intro hall
    obtain ⟨ℓ, hℓ⟩ := D.local_global hW hall
    exact hU ℓ hℓ
  push Not at this
  obtain ⟨Γ, hΓ, hna⟩ := this
  have hpos : (0 : ℤ) < ((∏ p ∈ Γ, p : ℕ) : ℤ) := by
    have : 0 < ∏ p ∈ Γ, p := prod_pos fun p hp => ((D.Γs_prime hΓ) p hp).1.pos
    exact_mod_cast this
  set c := (z % ((∏ p ∈ Γ, p : ℕ) : ℤ)).toNat with hcdef
  have hc : (c : ℤ) = z % ((∏ p ∈ Γ, p : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hzc : z ≡ (c : ℤ) [ZMOD ((∏ p ∈ Γ, p : ℕ) : ℤ)] := by
    rw [hc]; exact (Int.mod_modEq _ _).symm
  have hclt : c < ∏ p ∈ Γ, p := by
    have := Int.emod_lt_of_pos z hpos
    omega
  refine ⟨(Γ, c), D.mem_IA.2 ⟨hΓ, D.mem_Forb.2 ⟨hclt, fun h => hna ((D.allowed_congr hzc).2 h)⟩⟩,
    hzc, ?_⟩
  have hi : (Γ, c) ∈ D.IA :=
    D.mem_IA.2 ⟨hΓ, D.mem_Forb.2 ⟨hclt, fun h => hna ((D.allowed_congr hzc).2 h)⟩⟩
  exact (Int.natCast_dvd_natCast.2 (D.IA_δ_dvd hi)).trans hW

theorem prod_inj_Γs {Γ Γ' : Finset ℕ} (h : Γ ∈ D.Γs) (h' : Γ' ∈ D.Γs)
    (he : ∏ p ∈ Γ, p = ∏ p ∈ Γ', p) : Γ = Γ' := by
  rw [← Nat.primeFactors_prod (fun p hp => (D.Γs_prime h p hp).1),
    ← Nat.primeFactors_prod (fun p hp => (D.Γs_prime h' p hp).1), he]

theorem modA_injOn : Set.InjOn D.modA D.IA := by
  rintro ⟨Γ, c⟩ hi ⟨Γ', c'⟩ hi' he
  simp only [modA] at he
  have h1 := (D.mem_IA.1 hi).1
  have h1' := (D.mem_IA.1 hi').1
  have hd := D.IA_δ_dvd hi
  have hd' := D.IA_δ_dvd hi'
  simp only at h1 h1' hd hd'
  have hc1 : (∏ p ∈ Γ, p).Coprime (D.δ c') := coprime_prod_of_dvd_W _ (D.Γs_prime h1) hd'
  have hc2 : (∏ p ∈ Γ', p).Coprime (D.δ c) := coprime_prod_of_dvd_W _ (D.Γs_prime h1') hd
  have hdv1 : ∏ p ∈ Γ, p ∣ ∏ p ∈ Γ', p :=
    hc1.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _)
  have hdv2 : ∏ p ∈ Γ', p ∣ ∏ p ∈ Γ, p :=
    hc2.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right _ _)
  have hprod := Nat.dvd_antisymm hdv1 hdv2
  have hΓ := D.prod_inj_Γs h1 h1' hprod
  subst hΓ
  have hpos : 0 < ∏ p ∈ Γ, p := prod_pos fun p hp => ((D.Γs_prime h1) p hp).1.pos
  have hδ : D.δ c = D.δ c' := Nat.eq_of_mul_eq_mul_left hpos he
  have := D.δ_inj (D.IA_lt hi) (D.IA_lt hi') hδ
  simp only at this
  rw [this]

theorem modA_bounds {i : Finset ℕ × ℕ} (hi : i ∈ D.IA) :
    2 ≤ D.modA i ∧ D.modA i ≤ D.Dmax * D.Tdiv ∧ ∃ p, p.Prime ∧ D.y < p ∧ p ∣ D.modA i := by
  have h1 := (D.mem_IA.1 hi).1
  have hd := D.IA_δ_dvd hi
  have hdpos : 0 < D.δ i.2 := Nat.pos_of_dvd_of_pos hd (W_pos _ _)
  obtain ⟨p, hp⟩ := D.Γs_nonempty h1
  have hpp := D.Γs_prime h1 p hp
  have hdvd : p ∣ ∏ q ∈ i.1, q := dvd_prod_of_mem _ hp
  have hle : p ≤ ∏ q ∈ i.1, q := Nat.le_of_dvd (prod_pos fun q hq => ((D.Γs_prime h1) q hq).1.pos) hdvd
  refine ⟨?_, ?_, p, hpp.1, hpp.2, dvd_mul_of_dvd_left hdvd _⟩
  · unfold modA
    have := hpp.1.two_le
    calc 2 ≤ ∏ q ∈ i.1, q := by omega
      _ = (∏ q ∈ i.1, q) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdpos
  · unfold modA
    exact Nat.mul_le_mul (D.Γs_prod_le h1) (D.hDvle _ (D.δ_mem (D.IA_lt hi)))

/-! ### Assembling the systems -/

/-- Index type of all classes. -/
abbrev Idx : Type := (ℕ × ℕ × ℕ) ⊕ ((Finset ℕ × ℕ) ⊕ (Fin D.G × Words D.J D.b))

noncomputable def Iall : Finset D.Idx := (IW D.y D.Ts).disjSum (D.IA.disjSum univ)

noncomputable def md : D.Idx → ℕ := Sum.elim modW (Sum.elim D.modA (fun gw => D.μ gw.1 gw.2))

/-- Choice of a permutation of the words in every group. -/
abbrev Choice : Type := Fin D.G → Equiv.Perm (Words D.J D.b)

noncomputable def rs (σ : D.Choice) : D.Idx → ℤ :=
  Sum.elim resW (Sum.elim D.resA (fun gw => D.resM (D.μ gw.1 gw.2) (gw.1, σ gw.1 gw.2)))

open Classical in
noncomputable def core : Finset D.Idx :=
  univ.image fun gw => Sum.inr (Sum.inr gw)

theorem core_sub : D.core ⊆ D.Iall := by
  classical
  intro i hi
  rw [core, mem_image] at hi
  obtain ⟨gw, -, rfl⟩ := hi
  exact inr_mem_disjSum.2 (inr_mem_disjSum.2 (mem_univ _))

theorem md_injOn : Set.InjOn D.md D.Iall := by
  have hWb := fun {t} (ht : t ∈ IW D.y D.Ts) => modW_bounds ht
  intro i hi j hj he
  rw [mem_coe] at hi hj
  rcases i with t | i | gw <;> rcases j with t' | i' | gw' <;>
    simp only [Iall, inl_mem_disjSum, inr_mem_disjSum, mem_univ] at hi hj
  · simp only [md, Sum.elim_inl] at he

    rw [modW_injOn D.y D.Ts hi hj he]
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    obtain ⟨p, hp, hpy, hpd⟩ := (D.modA_bounds hj).2.2
    have := (hWb hi).2.2 p hp (he ▸ hpd)
    omega
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    have := (hWb hi).2.1
    have := D.hμL gw'.1 gw'.2
    have := D.hWL
    omega
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    obtain ⟨p, hp, hpy, hpd⟩ := (D.modA_bounds hi).2.2
    have := (hWb hj).2.2 p hp (he.symm ▸ hpd)
    omega
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    rw [D.modA_injOn hi hj he]
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    have := (D.modA_bounds hi).2.1
    have := D.hμL gw'.1 gw'.2
    have := D.hauxL
    omega
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    have := (hWb hj).2.1
    have := D.hμL gw.1 gw.2
    have := D.hWL
    omega
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    have := (D.modA_bounds hj).2.1
    have := D.hμL gw.1 gw.2
    have := D.hauxL
    omega
  · simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    obtain ⟨h1, h2⟩ := D.hμinj _ _ _ _ he
    rw [Prod.ext h1 h2]

theorem md_range : ∀ i ∈ D.Iall, D.md i ∈ Finset.Icc 2 x := by
  intro i hi
  rw [Finset.mem_Icc]
  rcases i with t | i | gw <;>
    simp only [Iall, inl_mem_disjSum, inr_mem_disjSum, mem_univ] at hi
  · have := modW_bounds hi
    have := D.hWL
    have := D.hLx
    simp only [md, Sum.elim_inl]
    omega
  · have := D.modA_bounds hi
    have := D.hauxL
    have := D.hLx
    simp only [md, Sum.elim_inr, Sum.elim_inl]
    omega
  · have := D.hμL gw.1 gw.2
    have := D.hμx gw.1 gw.2
    have := D.hL2
    simp only [md, Sum.elim_inr]
    omega

/-- **The construction for fixed data.**  Every choice of permutations yields a
covering system all of whose assigned classes are essential; distinct choices
give distinct minimal systems. -/
theorem lower_bounds :
    Nat.factorial (Fintype.card (Words D.J D.b)) ^ D.G ≤ F x ∧
      D.G * Fintype.card (Words D.J D.b) ≤ k x := by
  classical
  have hres := assemble (x := x) (C := D.Choice) D.Iall D.core D.md D.rs D.core_sub D.md_injOn
    D.md_range
    (by
      intro σ z
      by_cases hW : (W D.y D.Ts : ℤ) ∣ z
      · by_cases hU : ∃ ℓ, D.InU ℓ z
        · obtain ⟨⟨g, t⟩, hℓ⟩ := hU
          refine ⟨Sum.inr (Sum.inr (g, (σ g).symm t)), by simp [Iall], ?_⟩
          simp only [md, rs, Sum.elim_inr]
          rw [D.resM_spec]
          have := D.mainClass_of_InU g ((σ g).symm t) hℓ
          simpa using this
        · push Not at hU
          obtain ⟨i, hi, hz⟩ := D.exists_InA hW hU
          refine ⟨Sum.inr (Sum.inl i), by simp [Iall, hi], ?_⟩
          simp only [md, rs, Sum.elim_inr, Sum.elim_inl]
          exact (D.resA_spec hi z).2 hz
      · obtain ⟨t, ht, hz⟩ := exists_InW D.hyTs hW
        refine ⟨Sum.inl t, by simp [Iall, ht], ?_⟩
        simp only [md, rs, Sum.elim_inl]
        exact (resW_spec ht z).2 hz)
    (by
      intro σ i hi
      rw [core, mem_image] at hi
      obtain ⟨⟨g, w⟩, -, rfl⟩ := hi
      obtain ⟨z, hz⟩ := D.InU_nonempty (g, σ g w)
      refine ⟨z, ?_, ?_⟩
      · simp only [md, rs, Sum.elim_inr]
        rw [D.resM_spec]
        exact D.mainClass_of_InU g w hz
      · intro j hj hzj
        rcases j with t | i | ⟨g', w'⟩ <;>
          simp only [Iall, inl_mem_disjSum, inr_mem_disjSum, mem_univ] at hj
        · simp only [md, rs, Sum.elim_inl] at hzj
          exact absurd ((resW_spec hj z).1 hzj) (not_InW_of_dvd hj hz.1)
        · simp only [md, rs, Sum.elim_inr, Sum.elim_inl] at hzj
          exact absurd hz (D.not_InU_of_InA hj ((D.resA_spec hj z).1 hzj) _)
        · simp only [md, rs, Sum.elim_inr] at hzj
          rw [D.resM_spec] at hzj
          have := D.eq_of_InU_mainClass g' w' _ hz hzj
          simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, h2⟩ := this
          rw [(σ g).injective h2])
    (by
      intro σ σ' hne
      have : ∃ g, σ g ≠ σ' g := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨g, hg⟩ := this
      have : ∃ w, σ g w ≠ σ' g w := by
        by_contra h; push Not at h; exact hg (Equiv.ext h)
      obtain ⟨w, hw⟩ := this
      refine ⟨Sum.inr (Sum.inr (g, w)), by rw [core, mem_image]; exact ⟨(g, w), mem_univ _, rfl⟩, ?_⟩
      simp only [md, rs, Sum.elim_inr]
      intro hcon
      obtain ⟨z, hz⟩ := D.InU_nonempty (g, σ g w)
      have h1 : z ≡ D.resM (D.μ g w) (g, σ g w) [ZMOD (D.μ g w : ℤ)] :=
        (D.resM_spec g w _ z).2 (D.mainClass_of_InU g w hz)
      have h2 := (D.resM_spec g w _ z).1 (h1.trans hcon)
      have := D.eq_of_InU_mainClass g w _ hz h2
      simp only [Prod.mk.injEq, true_and] at this
      exact hw this)
  constructor
  · have := hres.1
    simpa [Choice, Fintype.card_perm, Fintype.card_fun] using this
  · have := hres.2
    rw [core, card_image_of_injective _ (fun a b h => by simpa using h), card_univ,
      Fintype.card_prod, Fintype.card_fin] at this
    exact this

end Data

end Erdos1188CoveringSystems
