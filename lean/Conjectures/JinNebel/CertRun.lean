import Conjectures.JinNebel.CertCore
import Conjectures.JinNebel.CertRun.Chunk1a
import Conjectures.JinNebel.CertRun.Chunk1b
import Conjectures.JinNebel.CertRun.Chunk1c
import Conjectures.JinNebel.CertRun.Chunk2a
import Conjectures.JinNebel.CertRun.Chunk2b
import Conjectures.JinNebel.CertRun.Chunk3a
import Conjectures.JinNebel.CertRun.Chunk3b
import Conjectures.JinNebel.CertRun.Chunk4
import Conjectures.JinNebel.CertRun.Chunk5

/-!
# §6, run: the finite certificate, checked by the kernel

The packed checker of `CertCore.lean` is run by `decide +kernel`: the kernel evaluates
`run … = true` by itself (arithmetic on `Nat` literals is done with GMP inside the kernel).
**No `native_decide`, no `Lean.ofReduceBool`.** The range `4 ≤ b ≤ 35`, `b ≤ a < thr b` is
cut into independent shards (`CertRun/Chunk*.lean`) so every module stays within the
repository's per-module memory cap (`-M8192`).
-/

namespace JinNebel

set_option maxHeartbeats 2000000 in
theorem thr_split {a b : ℕ} (h35 : b ≤ 35) (hab : a < thr b) :
    a < 525 ∨ (a < 1089 ∧ b ≤ 13) ∨ (a < 1998 ∧ b ≤ 6) := by
  unfold thr at hab; split_ifs at hab <;> omega

/-- The finite part of property (1), for the two shifts used. -/
theorem cert_finite {a b : ℕ} (h4 : 4 ≤ b) (h35 : b ≤ 35) (hba : b ≤ a) (hab : a < thr b) :
    Target a b (b + 1) ∧ Target a b (a + 1) := by
  have low : a < 525 → Target a b (b + 1) ∧ Target a b (a + 1) := fun h => by
    by_cases h1 : a < 150
    · exact chunk_sound chunk1a a (by omega) (by omega) b h35 h4 hba hab
    by_cases h2 : a < 235
    · exact chunk_sound chunk1b a (by omega) (by omega) b h35 h4 hba hab
    by_cases h3 : a < 300
    · exact chunk_sound chunk1c a (by omega) (by omega) b h35 h4 hba hab
    by_cases h4' : a < 365
    · exact chunk_sound chunk2a a (by omega) (by omega) b h35 h4 hba hab
    by_cases h5 : a < 430
    · exact chunk_sound chunk2b a (by omega) (by omega) b h35 h4 hba hab
    by_cases h6 : a < 480
    · exact chunk_sound chunk3a a (by omega) (by omega) b h35 h4 hba hab
    · exact chunk_sound chunk3b a (by omega) (by omega) b h35 h4 hba hab
  rcases thr_split h35 hab with h | ⟨h, hb⟩ | ⟨h, hb⟩
  · exact low h
  · by_cases h1 : a < 525
    · exact low h1
    · exact chunk_sound chunk4 a (by omega) (by omega) b hb h4 hba hab
  · by_cases h1 : a < 525
    · exact low h1
    by_cases h2 : a < 1089
    · exact chunk_sound chunk4 a (by omega) (by omega) b (by omega) h4 hba hab
    · exact chunk_sound chunk5 a (by omega) (by omega) b hb h4 hba hab

end JinNebel
