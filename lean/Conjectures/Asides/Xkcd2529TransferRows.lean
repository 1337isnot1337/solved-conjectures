import Conjectures.Asides.Xkcd2529Checker

/-! # A single row of the certificate is an identity of counts -/

namespace MarbleWalk.Sweep.Band
variable {b : Band} {d : Axis} {T : Table} {q : Poly} {a : Rule} {t : State}
  {l n x r : ℕ} {P : Path}

theorem follow_sound (hs : b.safe) (hr : b.represents d) (ha : a ∈ rules t)
    (f : Series) (out : ℕ → Option Poly)
    (h : ∀ U z, b.Models d l t U z → ∀ p, out z = some p → atDeg p n = readAt q n U f)
    (cs : List Letter) (hc : cs ⊆ a.letters) (hm : b.Models d l t P x)
    (p : Poly) (hp : b.follow out cs x = some p) :
    atDeg p n = readAt q n P (d.applyAll l cs f) := by
  induction cs generalizing x P p with
  | nil => exact h _ _ hm _ hp
  | cons c cs ih =>
    have he : c ∈ a.letters := hc (List.mem_cons_self)
    rw [Axis.applyAll,read_letter]
    rw [follow] at hp
    refine collect_via (b.letters_perm hr c) _ ?_ _ hp
    intro w hw y hy
    by_cases h' : x &&& d.bits w = 0
    · rw [ite_eq_left h'] at hy
      exact ih (fun _ e => hc (List.mem_cons_of_mem _ e))
        (hm.take hs hr ha he hw h') y hy
    rw [ite_eq_right h'] at hy
    rw [← Option.some.inj hy,atDeg,read_bad q n (mt (hm.clean hs hr ha he hw).mp h')]

theorem part_sound (hs : b.safe) (hr : b.represents d) (ha : a ∈ rules t)
    (hm : b.Models d l t P x)
    (h : a.cost ≤ n → ∀ U z, b.Models d (l+a.move) a.dest U z →
      ∀ p, (z,p) ∈ T a.dest → atDeg p (n-a.cost) =
        readAt q (n-a.cost) U (d.val r (l+a.move) a.dest))
    (p : Poly) (hp : b.part T x a = some p) :
    atDeg p n = readAt q n P (d.act r l a) := by
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hp
  rw [Axis.act,at_delay,read_shift]
  split
  next hn =>
    exact follow_sound hs hr ha _ _
      (fun U z hu _ he => h hn U _ (hu.move hs ha) _ (lookup_mem he)) a.letters
      (by exact List.Subset.refl _) hm y hy
  rfl

theorem valid_sound (hs : b.safe) (hr : b.represents d) (hv : b.valid T q)
    (hm : b.Models d l t P x) (hw : l+3*(2*n+t.pending)+3 ≤ r)
    (p : Poly) (hp : (x,p) ∈ T t) :
    atDeg p n = readAt q n P (d.val r l t) := by
  suffices ∀ m : ℕ, ∀ (t : State) (n l : ℕ) (P : Path) (x : ℕ), 2*n+t.pending = m →
      b.Models d l t P x → l+3*m+3 ≤ r → ∀ p, (x,p) ∈ T t →
      atDeg p n = readAt q n P (d.val r l t) from this _ t n l P x rfl hm hw p hp
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro t n l P x he hm hw p hp
    obtain ⟨y,hy,ey⟩ := valid_at hv hp
    rw [ey]
    by_cases ht : t = .stop
    · subst t
      simp [row] at hy
      rw [Axis.val,read_one _ _ hm.simple,hy]
    rw [row,ite_eq_right ht] at hy
    rw [Axis.run d r l _ (by omega) ht,map_list_sum,List.map_map]
    refine collect_sound (rules t) _ ?_ y hy
    intro a ha v hv
    apply part_sound hs hr ha hm _ v hv
    intro hn U z hz w hat
    obtain ⟨h1,h2⟩ := smaller ha
    have lt : 2*(n-a.cost)+a.dest.pending < m := by omega
    exact ih _ lt a.dest _ _ _ _ rfl hz (by omega) w hat

end MarbleWalk.Sweep.Band
