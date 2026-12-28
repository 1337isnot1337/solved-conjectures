import Conjectures.ZakSelfEmbedding.Degrees
import Conjectures.ZakSelfEmbedding.Cert01
import Conjectures.ZakSelfEmbedding.Cert02
import Conjectures.ZakSelfEmbedding.Cert03
import Conjectures.ZakSelfEmbedding.Cert04
import Conjectures.ZakSelfEmbedding.Cert05
import Conjectures.ZakSelfEmbedding.Cert06
import Conjectures.ZakSelfEmbedding.Cert07
import Conjectures.ZakSelfEmbedding.Cert08
import Conjectures.ZakSelfEmbedding.Cert09
import Conjectures.ZakSelfEmbedding.Cert10
import Conjectures.ZakSelfEmbedding.Cert11
import Conjectures.ZakSelfEmbedding.Cert12
import Conjectures.ZakSelfEmbedding.Cert13
import Conjectures.ZakSelfEmbedding.Cert14
import Conjectures.ZakSelfEmbedding.Cert15
import Conjectures.ZakSelfEmbedding.Cert16
import Conjectures.ZakSelfEmbedding.Cert17
import Conjectures.ZakSelfEmbedding.Cert18
import Conjectures.ZakSelfEmbedding.Cert19
import Conjectures.ZakSelfEmbedding.Cert20
import Conjectures.ZakSelfEmbedding.Cert21
import Conjectures.ZakSelfEmbedding.Cert22
import Conjectures.ZakSelfEmbedding.Cert23
import Conjectures.ZakSelfEmbedding.Cert24

/-!
# The certificates, collected

One theorem for each order and maximum degree, and one for each extension or descent.
-/

namespace ZakSelfEmbedding

private lemma forall_cons_append {α : Type*} {P : α → Prop} {l l' : List α} (h : ∀ x ∈ l, P x)
    (h' : ∀ x ∈ l', P x) : ∀ x ∈ l ++ l', P x := List.forall_mem_append.mpr ⟨h, h'⟩

theorem cT8 : ∀ v ∈ lowVecs 8,
    Cert 8 listT8 lowClique false v := fun v hv =>
  (certs_of_gens cT8_1) v
  ((by decide +kernel : ∀ v ∈ lowVecs 8, v ∈
    [[(1, 0), (2, 0), (0, 0), (3, 8)],
    [(1, 1), (2, 0), (0, 0), (3, 7)], [(1, 2), (2, 0), (0, 0), (3, 6)],
    [(1, 0), (2, 2), (0, 0), (3, 6)]]) v hv)

theorem cT9 : ∀ v ∈ lowVecs 9,
    Cert 9 listT9 lowClique false v := fun v hv =>
  (certs_of_gens cT9_1) v
  ((by decide +kernel : ∀ v ∈ lowVecs 9, v ∈
    [[(1, 0), (2, 0), (0, 1), (3, 8)],
    [(1, 0), (2, 1), (0, 0), (3, 8)], [(1, 1), (2, 1), (0, 0), (3, 7)],
    [(1, 0), (2, 3), (0, 0), (3, 6)]]) v hv)

theorem cT10 : ∀ v ∈ lowVecs 10,
    Cert 10 listT10 lowClique false v := fun v hv =>
  (certs_of_gens cT10_1) v
  ((by decide +kernel : ∀ v ∈ lowVecs 10, v ∈
    [[(1, 0), (2, 0), (0, 0), (3, 10)],
    [(1, 1), (2, 0), (0, 0), (3, 9)], [(1, 2), (2, 0), (0, 0), (3, 8)],
    [(1, 0), (2, 2), (0, 0), (3, 8)]]) v hv)

theorem cT11 : ∀ v ∈ lowVecs 11,
    Cert 11 listT11 lowClique false v := fun v hv =>
  (certs_of_gens cT11_1) v
  ((by decide +kernel : ∀ v ∈ lowVecs 11, v ∈
    [[(1, 0), (2, 0), (0, 1), (3, 10)],
    [(1, 0), (2, 1), (0, 0), (3, 10)], [(1, 1), (2, 1), (0, 0), (3, 9)],
    [(1, 0), (2, 3), (0, 0), (3, 8)]]) v hv)

theorem cT12 : ∀ v ∈ lowVecs 12,
    Cert 12 listT12 lowClique false v := fun v hv =>
  (forall_cons_append (certs_of_parts 5 3 (by norm_num) (by
      intro r hr
      interval_cases r
      · exact ⟨_, _, cT12_1⟩
      · exact ⟨_, _, cT12_2⟩
      · exact ⟨_, _, cT12_3⟩))
    (certs_of_gens cT12_4)) v
  ((by decide +kernel : ∀ v ∈ lowVecs 12, v ∈
    [[(1, 0), (2, 0), (0, 0), (3, 12)]] ++
    ([[(1, 1), (2, 0), (0, 0), (3, 11)],
    [(1, 2), (2, 0), (0, 0), (3, 10)], [(1, 0), (2, 2), (0, 0), (3, 10)]])) v hv)

theorem cDT8 : DescCert 8 []
    ⟨3, 7, 0, false, 0, prs8⟩ listT8 :=
  forall_cons_append (descCert_of_descends cDT8_1)
    (forall_cons_append (descCert_of_descends cDT8_2)
    (descCert_of_descends cDT8_3))

theorem cDT9 : DescCert 9 []
    ⟨3, 8, 0, false, 0, prs9⟩ listT9 :=
  forall_cons_append (descCert_of_descends cDT9_1)
    (descCert_of_descends cDT9_2)

theorem cDT10 : DescCert 10 []
    ⟨3, 11, 0, false, 0, prs10⟩ listT10 :=
  forall_cons_append (descCert_of_descends cDT10_1)
    (descCert_of_descends cDT10_2)

theorem cDT11 : DescCert 11 []
    ⟨3, 12, 0, false, exc11, prs11⟩ listT11 :=
  descCert_of_descends cDT11_1

theorem cDT12 : DescCert 12 []
    ⟨3, 14, 0, false, 0, prs12⟩ listT12 :=
  descCert_of_descends cDT12_1

theorem cX13s : ExtCert 13 listE13
    ⟨3, 100, 0, false, 0, prs13⟩ 12 (subs 12 0 ++ (subs 12 1 ++ subs 12 2)) listT12 :=
  extCert_of_exts cX13s_1

theorem cX14s : ExtCert 14 listE14
    ⟨3, 100, 0, false, 0, prs14⟩ 13 (subs 13 0 ++ (subs 13 1 ++ subs 13 2)) listE13 :=
  extCert_of_exts cX14s_1

theorem cX15s : ExtCert 15 []
    ⟨3, 100, 0, false, 0, prs15⟩ 14 (subs 14 0 ++ (subs 14 1 ++ subs 14 2)) listE14 :=
  extCert_of_exts cX15s_1

theorem cDT13 : DescCert 13 []
    ⟨3, 16, 0, false, 0, prs13⟩ listE13 :=
  descCert_of_descends cDT13_1

theorem cDT14 : DescCert 14 []
    ⟨3, 18, 0, false, exc14, prs14⟩ listE14 :=
  descCert_of_descends cDT14_1

theorem cU9D4 : ∀ v ∈ (vecs 2 9 24 0).filter (okv 4 true),
    Cert 9 listL9 free false v := fun v hv =>
  (forall_cons_append (certs_of_gens cU9D4_1)
    (forall_cons_append (certs_of_gens cU9D4_2)
    (forall_cons_append (certs_of_gens cU9D4_3)
    (forall_cons_append (certs_of_gens cU9D4_4)
    (forall_cons_append (certs_of_gens cU9D4_5)
    (forall_cons_append (certs_of_gens cU9D4_6)
    (certs_of_gens cU9D4_7))))))) v
  ((by decide +kernel : ∀ v ∈ (vecs 2 9 24 0).filter (okv 4 true), v ∈
    [[(1, 4), (4, 5), (3, 0), (2, 0), (0, 0)],
    [(1, 3), (4, 4), (3, 1), (2, 1), (0, 0)],
    [(1, 2), (4, 4), (3, 0), (2, 3), (0, 0)],
    [(1, 3), (4, 3), (3, 3), (2, 0), (0, 0)]] ++
    ([[(1, 2), (4, 3), (3, 2), (2, 2), (0, 0)]] ++
    ([[(1, 1), (4, 3), (3, 1), (2, 4), (0, 0)],
    [(1, 0), (4, 3), (3, 0), (2, 6), (0, 0)]] ++
    ([[(1, 2), (4, 2), (3, 4), (2, 1), (0, 0)]] ++
    ([[(1, 1), (4, 2), (3, 3), (2, 3), (0, 0)]] ++
    ([[(1, 0), (4, 2), (3, 2), (2, 5), (0, 0)],
    [(1, 2), (4, 1), (3, 6), (2, 0), (0, 0)]] ++
    ([[(1, 1), (4, 1), (3, 5), (2, 2), (0, 0)],
    [(1, 0), (4, 1), (3, 4), (2, 4), (0, 0)]]))))))) v hv)

theorem cU9D5 : ∀ v ∈ (vecs 3 9 22 0).filter (okv 5 true),
    Cert 9 listL9 free false v := fun v hv =>
  (forall_cons_append (certs_of_gens cU9D5_1)
    (forall_cons_append (certs_of_gens cU9D5_2)
    (certs_of_gens cU9D5_3))) v
  ((by decide +kernel : ∀ v ∈ (vecs 3 9 22 0).filter (okv 5 true), v ∈
    [[(1, 5), (5, 3), (4, 0), (3, 0), (2, 1), (0, 0)],
    [(1, 5), (5, 2), (4, 1), (3, 1), (2, 0), (0, 0)],
    [(1, 4), (5, 2), (4, 1), (3, 0), (2, 2), (0, 0)],
    [(1, 4), (5, 2), (4, 0), (3, 2), (2, 1), (0, 0)],
    [(1, 3), (5, 2), (4, 0), (3, 1), (2, 3), (0, 0)],
    [(1, 2), (5, 2), (4, 0), (3, 0), (2, 5), (0, 0)],
    [(1, 5), (5, 1), (4, 3), (3, 0), (2, 0), (0, 0)],
    [(1, 4), (5, 1), (4, 2), (3, 1), (2, 1), (0, 0)],
    [(1, 3), (5, 1), (4, 2), (3, 0), (2, 3), (0, 0)],
    [(1, 4), (5, 1), (4, 1), (3, 3), (2, 0), (0, 0)]] ++
    ([[(1, 3), (5, 1), (4, 1), (3, 2), (2, 2), (0, 0)],
    [(1, 2), (5, 1), (4, 1), (3, 1), (2, 4), (0, 0)],
    [(1, 1), (5, 1), (4, 1), (3, 0), (2, 6), (0, 0)],
    [(1, 3), (5, 1), (4, 0), (3, 4), (2, 1), (0, 0)]] ++
    ([[(1, 2), (5, 1), (4, 0), (3, 3), (2, 3), (0, 0)],
    [(1, 1), (5, 1), (4, 0), (3, 2), (2, 5), (0, 0)],
    [(1, 0), (5, 1), (4, 0), (3, 1), (2, 7), (0, 0)]]))) v hv)

theorem cU9D6 : ∀ v ∈ (vecs 4 9 20 0).filter (okv 6 true),
    Cert 9 listL9 free false v := fun v hv =>
  (certs_of_gens cU9D6_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 4 9 20 0).filter (okv 6 true), v ∈
    [[(1, 6), (6, 2), (5, 0), (4, 0), (3, 0), (2, 1), (0, 0)],
    [(1, 6), (6, 1), (5, 1), (4, 0), (3, 1), (2, 0), (0, 0)],
    [(1, 5), (6, 1), (5, 1), (4, 0), (3, 0), (2, 2), (0, 0)],
    [(1, 6), (6, 1), (5, 0), (4, 2), (3, 0), (2, 0), (0, 0)],
    [(1, 5), (6, 1), (5, 0), (4, 1), (3, 1), (2, 1), (0, 0)],
    [(1, 4), (6, 1), (5, 0), (4, 1), (3, 0), (2, 3), (0, 0)],
    [(1, 5), (6, 1), (5, 0), (4, 0), (3, 3), (2, 0), (0, 0)],
    [(1, 4), (6, 1), (5, 0), (4, 0), (3, 2), (2, 2), (0, 0)],
    [(1, 3), (6, 1), (5, 0), (4, 0), (3, 1), (2, 4), (0, 0)],
    [(1, 2), (6, 1), (5, 0), (4, 0), (3, 0), (2, 6), (0, 0)]]) v hv)

theorem cU9D7 : ∀ v ∈ (vecs 5 9 18 0).filter (okv 7 true),
    Cert 9 listL9 free false v := fun v hv =>
  (certs_of_gens cU9D7_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 5 9 18 0).filter (okv 7 true), v ∈
    [[(1, 7), (7, 1), (6, 0), (5, 0), (4, 1), (3, 0), (2, 0), (0, 0)],
    [(1, 6), (7, 1), (6, 0), (5, 0), (4, 0), (3, 1), (2, 1), (0, 0)],
    [(1, 5), (7, 1), (6, 0), (5, 0), (4, 0), (3, 0), (2, 3), (0, 0)]]) v hv)

theorem cU9D8 : ∀ v ∈ (vecs 6 9 16 0).filter (okv 8 true),
    Cert 9 listL9 free false v := fun v hv =>
  (certs_of_gens cU9D8_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 6 9 16 0).filter (okv 8 true), v ∈
    [[(1, 8), (8, 1), (7, 0), (6, 0), (5, 0), (4, 0), (3, 0), (2, 0), (0, 0)]]) v hv)

theorem cU10D4 : ∀ v ∈ (vecs 2 10 26 0).filter (okv 4 true),
    Cert 10 listL10 (leafRule 10) false v := fun v hv =>
  (forall_cons_append (certs_of_gens cU10D4_1)
    (forall_cons_append (certs_of_gens cU10D4_2)
    (certs_of_gens cU10D4_3))) v
  ((by decide +kernel : ∀ v ∈ (vecs 2 10 26 0).filter (okv 4 true), v ∈
    [[(1, 4), (4, 5), (3, 0), (2, 1), (0, 0)],
    [(1, 4), (4, 4), (3, 2), (2, 0), (0, 0)],
    [(1, 3), (4, 4), (3, 1), (2, 2), (0, 0)],
    [(1, 2), (4, 4), (3, 0), (2, 4), (0, 0)],
    [(1, 3), (4, 3), (3, 3), (2, 1), (0, 0)],
    [(1, 2), (4, 3), (3, 2), (2, 3), (0, 0)],
    [(1, 1), (4, 3), (3, 1), (2, 5), (0, 0)],
    [(1, 0), (4, 3), (3, 0), (2, 7), (0, 0)],
    [(1, 3), (4, 2), (3, 5), (2, 0), (0, 0)],
    [(1, 2), (4, 2), (3, 4), (2, 2), (0, 0)],
    [(1, 1), (4, 2), (3, 3), (2, 4), (0, 0)]] ++
    ([[(1, 0), (4, 2), (3, 2), (2, 6), (0, 0)],
    [(1, 2), (4, 1), (3, 6), (2, 1), (0, 0)],
    [(1, 1), (4, 1), (3, 5), (2, 3), (0, 0)]] ++
    ([[(1, 0), (4, 1), (3, 4), (2, 5), (0, 0)]]))) v hv)

theorem cU10D5 : ∀ v ∈ (vecs 3 10 24 0).filter (okv 5 true),
    Cert 10 listL10 (leafRule 10) false v := fun v hv =>
  (forall_cons_append (certs_of_gens cU10D5_1)
    (certs_of_gens cU10D5_2)) v
  ((by decide +kernel : ∀ v ∈ (vecs 3 10 24 0).filter (okv 5 true), v ∈
    [[(1, 6), (5, 3), (4, 0), (3, 1), (2, 0), (0, 0)],
    [(1, 5), (5, 3), (4, 0), (3, 0), (2, 2), (0, 0)],
    [(1, 6), (5, 2), (4, 2), (3, 0), (2, 0), (0, 0)],
    [(1, 5), (5, 2), (4, 1), (3, 1), (2, 1), (0, 0)],
    [(1, 4), (5, 2), (4, 1), (3, 0), (2, 3), (0, 0)],
    [(1, 5), (5, 2), (4, 0), (3, 3), (2, 0), (0, 0)],
    [(1, 4), (5, 2), (4, 0), (3, 2), (2, 2), (0, 0)],
    [(1, 3), (5, 2), (4, 0), (3, 1), (2, 4), (0, 0)],
    [(1, 2), (5, 2), (4, 0), (3, 0), (2, 6), (0, 0)],
    [(1, 5), (5, 1), (4, 3), (3, 0), (2, 1), (0, 0)],
    [(1, 5), (5, 1), (4, 2), (3, 2), (2, 0), (0, 0)],
    [(1, 4), (5, 1), (4, 2), (3, 1), (2, 2), (0, 0)],
    [(1, 3), (5, 1), (4, 2), (3, 0), (2, 4), (0, 0)],
    [(1, 4), (5, 1), (4, 1), (3, 3), (2, 1), (0, 0)],
    [(1, 3), (5, 1), (4, 1), (3, 2), (2, 3), (0, 0)],
    [(1, 2), (5, 1), (4, 1), (3, 1), (2, 5), (0, 0)],
    [(1, 1), (5, 1), (4, 1), (3, 0), (2, 7), (0, 0)],
    [(1, 4), (5, 1), (4, 0), (3, 5), (2, 0), (0, 0)],
    [(1, 3), (5, 1), (4, 0), (3, 4), (2, 2), (0, 0)]] ++
    ([[(1, 2), (5, 1), (4, 0), (3, 3), (2, 4), (0, 0)],
    [(1, 1), (5, 1), (4, 0), (3, 2), (2, 6), (0, 0)],
    [(1, 0), (5, 1), (4, 0), (3, 1), (2, 8), (0, 0)]])) v hv)

theorem cU10D6 : ∀ v ∈ (vecs 4 10 22 0).filter (okv 6 true),
    Cert 10 listL10 (leafRule 10) false v := fun v hv =>
  (certs_of_gens cU10D6_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 4 10 22 0).filter (okv 6 true), v ∈
    [[(1, 7), (6, 2), (5, 0), (4, 0), (3, 1), (2, 0), (0, 0)],
    [(1, 6), (6, 2), (5, 0), (4, 0), (3, 0), (2, 2), (0, 0)],
    [(1, 7), (6, 1), (5, 1), (4, 1), (3, 0), (2, 0), (0, 0)],
    [(1, 6), (6, 1), (5, 1), (4, 0), (3, 1), (2, 1), (0, 0)],
    [(1, 5), (6, 1), (5, 1), (4, 0), (3, 0), (2, 3), (0, 0)],
    [(1, 6), (6, 1), (5, 0), (4, 2), (3, 0), (2, 1), (0, 0)],
    [(1, 6), (6, 1), (5, 0), (4, 1), (3, 2), (2, 0), (0, 0)],
    [(1, 5), (6, 1), (5, 0), (4, 1), (3, 1), (2, 2), (0, 0)],
    [(1, 4), (6, 1), (5, 0), (4, 1), (3, 0), (2, 4), (0, 0)],
    [(1, 5), (6, 1), (5, 0), (4, 0), (3, 3), (2, 1), (0, 0)],
    [(1, 4), (6, 1), (5, 0), (4, 0), (3, 2), (2, 3), (0, 0)],
    [(1, 3), (6, 1), (5, 0), (4, 0), (3, 1), (2, 5), (0, 0)],
    [(1, 2), (6, 1), (5, 0), (4, 0), (3, 0), (2, 7), (0, 0)]]) v hv)

theorem cU10D7 : ∀ v ∈ (vecs 5 10 20 0).filter (okv 7 true),
    Cert 10 listL10 (leafRule 10) false v := fun v hv =>
  (certs_of_gens cU10D7_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 5 10 20 0).filter (okv 7 true), v ∈
    [[(1, 8), (7, 1), (6, 0), (5, 1), (4, 0), (3, 0), (2, 0), (0, 0)],
    [(1, 7), (7, 1), (6, 0), (5, 0), (4, 1), (3, 0), (2, 1), (0, 0)],
    [(1, 7), (7, 1), (6, 0), (5, 0), (4, 0), (3, 2), (2, 0), (0, 0)],
    [(1, 6), (7, 1), (6, 0), (5, 0), (4, 0), (3, 1), (2, 2), (0, 0)],
    [(1, 5), (7, 1), (6, 0), (5, 0), (4, 0), (3, 0), (2, 4), (0, 0)]]) v hv)

theorem cU10D8 : ∀ v ∈ (vecs 6 10 18 0).filter (okv 8 true),
    Cert 10 listL10 (leafRule 10) false v := fun v hv =>
  (certs_of_gens cU10D8_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 6 10 18 0).filter (okv 8 true), v ∈
    [[(1, 8), (8, 1), (7, 0), (6, 0), (5, 0), (4, 0), (3, 0), (2, 1), (0, 0)]]) v hv)

theorem cX10 : ExtCert 10 listL10
    ⟨4, 13, 17, true, 0, prs10⟩ 9 (subs 9 1) listL9 :=
  forall_cons_append (extCert_of_exts cX10_1)
    (forall_cons_append (extCert_of_exts cX10_2)
    (extCert_of_exts cX10_3))

theorem cU11D4 : ∀ v ∈ (vecs 2 11 28 0).filter (okv 4 true),
    Cert 11 listL11 (leafRule 11) false v := fun v hv =>
  (forall_cons_append (certs_of_gens cU11D4_1)
    (forall_cons_append (certs_of_gens cU11D4_2)
    (forall_cons_append (certs_of_gens cU11D4_3)
    (forall_cons_append (certs_of_gens cU11D4_4)
    (forall_cons_append (certs_of_gens cU11D4_5)
    (forall_cons_append (certs_of_gens cU11D4_6)
    (certs_of_parts 3 2 (by norm_num) (by
      intro r hr
      interval_cases r
      · exact ⟨_, _, cU11D4_7⟩
      · exact ⟨_, _, cU11D4_8⟩)))))))) v
  ((by decide +kernel : ∀ v ∈ (vecs 2 11 28 0).filter (okv 4 true), v ∈
    [[(1, 5), (4, 5), (3, 1), (2, 0), (0, 0)],
    [(1, 4), (4, 5), (3, 0), (2, 2), (0, 0)],
    [(1, 4), (4, 4), (3, 2), (2, 1), (0, 0)],
    [(1, 3), (4, 4), (3, 1), (2, 3), (0, 0)],
    [(1, 2), (4, 4), (3, 0), (2, 5), (0, 0)],
    [(1, 4), (4, 3), (3, 4), (2, 0), (0, 0)],
    [(1, 3), (4, 3), (3, 3), (2, 2), (0, 0)]] ++
    ([[(1, 2), (4, 3), (3, 2), (2, 4), (0, 0)]] ++
    ([[(1, 1), (4, 3), (3, 1), (2, 6), (0, 0)],
    [(1, 0), (4, 3), (3, 0), (2, 8), (0, 0)],
    [(1, 3), (4, 2), (3, 5), (2, 1), (0, 0)]] ++
    ([[(1, 2), (4, 2), (3, 4), (2, 3), (0, 0)],
    [(1, 1), (4, 2), (3, 3), (2, 5), (0, 0)]] ++
    ([[(1, 0), (4, 2), (3, 2), (2, 7), (0, 0)]] ++
    ([[(1, 3), (4, 1), (3, 7), (2, 0), (0, 0)],
    [(1, 2), (4, 1), (3, 6), (2, 2), (0, 0)],
    [(1, 1), (4, 1), (3, 5), (2, 4), (0, 0)]] ++
    ([[(1, 0), (4, 1), (3, 4), (2, 6), (0, 0)]]))))))) v hv)

theorem cU11D5 : ∀ v ∈ (vecs 3 11 26 0).filter (okv 5 true),
    Cert 11 listL11 (leafRule 11) false v := fun v hv =>
  (certs_of_gens cU11D5_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 3 11 26 0).filter (okv 5 true), v ∈
    [[(1, 7), (5, 3), (4, 1), (3, 0), (2, 0), (0, 0)],
    [(1, 6), (5, 3), (4, 0), (3, 1), (2, 1), (0, 0)],
    [(1, 5), (5, 3), (4, 0), (3, 0), (2, 3), (0, 0)],
    [(1, 6), (5, 2), (4, 2), (3, 0), (2, 1), (0, 0)],
    [(1, 6), (5, 2), (4, 1), (3, 2), (2, 0), (0, 0)],
    [(1, 5), (5, 2), (4, 1), (3, 1), (2, 2), (0, 0)],
    [(1, 4), (5, 2), (4, 1), (3, 0), (2, 4), (0, 0)],
    [(1, 5), (5, 2), (4, 0), (3, 3), (2, 1), (0, 0)],
    [(1, 4), (5, 2), (4, 0), (3, 2), (2, 3), (0, 0)],
    [(1, 3), (5, 2), (4, 0), (3, 1), (2, 5), (0, 0)],
    [(1, 2), (5, 2), (4, 0), (3, 0), (2, 7), (0, 0)],
    [(1, 6), (5, 1), (4, 3), (3, 1), (2, 0), (0, 0)],
    [(1, 5), (5, 1), (4, 3), (3, 0), (2, 2), (0, 0)],
    [(1, 5), (5, 1), (4, 2), (3, 2), (2, 1), (0, 0)],
    [(1, 4), (5, 1), (4, 2), (3, 1), (2, 3), (0, 0)],
    [(1, 3), (5, 1), (4, 2), (3, 0), (2, 5), (0, 0)],
    [(1, 5), (5, 1), (4, 1), (3, 4), (2, 0), (0, 0)],
    [(1, 4), (5, 1), (4, 1), (3, 3), (2, 2), (0, 0)],
    [(1, 3), (5, 1), (4, 1), (3, 2), (2, 4), (0, 0)],
    [(1, 2), (5, 1), (4, 1), (3, 1), (2, 6), (0, 0)],
    [(1, 1), (5, 1), (4, 1), (3, 0), (2, 8), (0, 0)],
    [(1, 4), (5, 1), (4, 0), (3, 5), (2, 1), (0, 0)],
    [(1, 3), (5, 1), (4, 0), (3, 4), (2, 3), (0, 0)],
    [(1, 2), (5, 1), (4, 0), (3, 3), (2, 5), (0, 0)],
    [(1, 1), (5, 1), (4, 0), (3, 2), (2, 7), (0, 0)],
    [(1, 0), (5, 1), (4, 0), (3, 1), (2, 9), (0, 0)]]) v hv)

theorem cU11D6 : ∀ v ∈ (vecs 4 11 24 0).filter (okv 6 true),
    Cert 11 listL11 (leafRule 11) false v := fun v hv =>
  (certs_of_gens cU11D6_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 4 11 24 0).filter (okv 6 true), v ∈
    [[(1, 8), (6, 2), (5, 0), (4, 1), (3, 0), (2, 0), (0, 0)],
    [(1, 7), (6, 2), (5, 0), (4, 0), (3, 1), (2, 1), (0, 0)],
    [(1, 6), (6, 2), (5, 0), (4, 0), (3, 0), (2, 3), (0, 0)],
    [(1, 8), (6, 1), (5, 2), (4, 0), (3, 0), (2, 0), (0, 0)],
    [(1, 7), (6, 1), (5, 1), (4, 1), (3, 0), (2, 1), (0, 0)],
    [(1, 7), (6, 1), (5, 1), (4, 0), (3, 2), (2, 0), (0, 0)],
    [(1, 6), (6, 1), (5, 1), (4, 0), (3, 1), (2, 2), (0, 0)],
    [(1, 5), (6, 1), (5, 1), (4, 0), (3, 0), (2, 4), (0, 0)],
    [(1, 7), (6, 1), (5, 0), (4, 2), (3, 1), (2, 0), (0, 0)],
    [(1, 6), (6, 1), (5, 0), (4, 2), (3, 0), (2, 2), (0, 0)],
    [(1, 6), (6, 1), (5, 0), (4, 1), (3, 2), (2, 1), (0, 0)],
    [(1, 5), (6, 1), (5, 0), (4, 1), (3, 1), (2, 3), (0, 0)],
    [(1, 4), (6, 1), (5, 0), (4, 1), (3, 0), (2, 5), (0, 0)],
    [(1, 6), (6, 1), (5, 0), (4, 0), (3, 4), (2, 0), (0, 0)],
    [(1, 5), (6, 1), (5, 0), (4, 0), (3, 3), (2, 2), (0, 0)],
    [(1, 4), (6, 1), (5, 0), (4, 0), (3, 2), (2, 4), (0, 0)],
    [(1, 3), (6, 1), (5, 0), (4, 0), (3, 1), (2, 6), (0, 0)],
    [(1, 2), (6, 1), (5, 0), (4, 0), (3, 0), (2, 8), (0, 0)]]) v hv)

theorem cU11D7 : ∀ v ∈ (vecs 5 11 22 0).filter (okv 7 true),
    Cert 11 listL11 (leafRule 11) false v := fun v hv =>
  (certs_of_gens cU11D7_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 5 11 22 0).filter (okv 7 true), v ∈
    [[(1, 9), (7, 1), (6, 1), (5, 0), (4, 0), (3, 0), (2, 0), (0, 0)],
    [(1, 8), (7, 1), (6, 0), (5, 1), (4, 0), (3, 0), (2, 1), (0, 0)],
    [(1, 8), (7, 1), (6, 0), (5, 0), (4, 1), (3, 1), (2, 0), (0, 0)],
    [(1, 7), (7, 1), (6, 0), (5, 0), (4, 1), (3, 0), (2, 2), (0, 0)],
    [(1, 7), (7, 1), (6, 0), (5, 0), (4, 0), (3, 2), (2, 1), (0, 0)],
    [(1, 6), (7, 1), (6, 0), (5, 0), (4, 0), (3, 1), (2, 3), (0, 0)],
    [(1, 5), (7, 1), (6, 0), (5, 0), (4, 0), (3, 0), (2, 5), (0, 0)]]) v hv)

theorem cU11D8 : ∀ v ∈ (vecs 6 11 20 0).filter (okv 8 true),
    Cert 11 listL11 (leafRule 11) false v := fun v hv =>
  (certs_of_gens cU11D8_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 6 11 20 0).filter (okv 8 true), v ∈
    [[(1, 9), (8, 1), (7, 0), (6, 0), (5, 0), (4, 0), (3, 1), (2, 0), (0, 0)],
    [(1, 8), (8, 1), (7, 0), (6, 0), (5, 0), (4, 0), (3, 0), (2, 2), (0, 0)]]) v hv)

theorem cX11 : ExtCert 11 listL11
    ⟨4, 14, 18, true, 0, prs11⟩ 10 (subs 10 1) listL10 :=
  forall_cons_append (extCert_of_exts cX11_1)
    (extCert_of_exts cX11_2)

theorem cU12D4 : ∀ v ∈ (vecs 2 12 30 0).filter (okv 4 true),
    Cert 12 listL12 (leafRule 12) false v := fun v hv =>
  (forall_cons_append (certs_of_gens cU12D4_1)
    (forall_cons_append (certs_of_parts 5 3 (by norm_num) (by
      intro r hr
      interval_cases r
      · exact ⟨_, _, cU12D4_2⟩
      · exact ⟨_, _, cU12D4_3⟩
      · exact ⟨_, _, cU12D4_4⟩))
    (forall_cons_append (certs_of_gens cU12D4_5)
    (forall_cons_append (certs_of_parts 5 5 (by norm_num) (by
      intro r hr
      interval_cases r
      · exact ⟨_, _, cU12D4_6⟩
      · exact ⟨_, _, cU12D4_7⟩
      · exact ⟨_, _, cU12D4_8⟩
      · exact ⟨_, _, cU12D4_9⟩
      · exact ⟨_, _, cU12D4_10⟩))
    (forall_cons_append (certs_of_gens cU12D4_11)
    (forall_cons_append (certs_of_parts 3 4 (by norm_num) (by
      intro r hr
      interval_cases r
      · exact ⟨_, _, cU12D4_12⟩
      · exact ⟨_, _, cU12D4_13⟩
      · exact ⟨_, _, cU12D4_14⟩
      · exact ⟨_, _, cU12D4_15⟩))
    (forall_cons_append (certs_of_gens cU12D4_16)
    (forall_cons_append (certs_of_parts 5 3 (by norm_num) (by
      intro r hr
      interval_cases r
      · exact ⟨_, _, cU12D4_17⟩
      · exact ⟨_, _, cU12D4_18⟩
      · exact ⟨_, _, cU12D4_19⟩))
    (forall_cons_append (certs_of_gens cU12D4_20)
    (certs_of_parts 4 11 (by norm_num) (by
      intro r hr
      interval_cases r
      · exact ⟨_, _, cU12D4_21⟩
      · exact ⟨_, _, cU12D4_22⟩
      · exact ⟨_, _, cU12D4_23⟩
      · exact ⟨_, _, cU12D4_24⟩
      · exact ⟨_, _, cU12D4_25⟩
      · exact ⟨_, _, cU12D4_26⟩
      · exact ⟨_, _, cU12D4_27⟩
      · exact ⟨_, _, cU12D4_28⟩
      · exact ⟨_, _, cU12D4_29⟩
      · exact ⟨_, _, cU12D4_30⟩
      · exact ⟨_, _, cU12D4_31⟩))))))))))) v
  ((by decide +kernel : ∀ v ∈ (vecs 2 12 30 0).filter (okv 4 true), v ∈
    [[(1, 6), (4, 6), (3, 0), (2, 0), (0, 0)],
    [(1, 5), (4, 5), (3, 1), (2, 1), (0, 0)],
    [(1, 4), (4, 5), (3, 0), (2, 3), (0, 0)],
    [(1, 5), (4, 4), (3, 3), (2, 0), (0, 0)],
    [(1, 4), (4, 4), (3, 2), (2, 2), (0, 0)],
    [(1, 3), (4, 4), (3, 1), (2, 4), (0, 0)],
    [(1, 2), (4, 4), (3, 0), (2, 6), (0, 0)],
    [(1, 4), (4, 3), (3, 4), (2, 1), (0, 0)],
    [(1, 3), (4, 3), (3, 3), (2, 3), (0, 0)]] ++
    ([[(1, 2), (4, 3), (3, 2), (2, 5), (0, 0)]] ++
    ([[(1, 1), (4, 3), (3, 1), (2, 7), (0, 0)],
    [(1, 0), (4, 3), (3, 0), (2, 9), (0, 0)],
    [(1, 4), (4, 2), (3, 6), (2, 0), (0, 0)],
    [(1, 3), (4, 2), (3, 5), (2, 2), (0, 0)]] ++
    ([[(1, 2), (4, 2), (3, 4), (2, 4), (0, 0)]] ++
    ([[(1, 1), (4, 2), (3, 3), (2, 6), (0, 0)]] ++
    ([[(1, 0), (4, 2), (3, 2), (2, 8), (0, 0)]] ++
    ([[(1, 3), (4, 1), (3, 7), (2, 1), (0, 0)]] ++
    ([[(1, 2), (4, 1), (3, 6), (2, 3), (0, 0)]] ++
    ([[(1, 1), (4, 1), (3, 5), (2, 5), (0, 0)]] ++
    ([[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]])))))))))) v hv)

theorem cU12D5 : ∀ v ∈ (vecs 3 12 28 0).filter (okv 5 true),
    Cert 12 listL12 (leafRule 12) false v := fun v hv =>
  (certs_of_gens cU12D5_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 3 12 28 0).filter (okv 5 true), v ∈
    [[(1, 8), (5, 4), (4, 0), (3, 0), (2, 0), (0, 0)],
    [(1, 7), (5, 3), (4, 1), (3, 0), (2, 1), (0, 0)],
    [(1, 7), (5, 3), (4, 0), (3, 2), (2, 0), (0, 0)],
    [(1, 6), (5, 3), (4, 0), (3, 1), (2, 2), (0, 0)],
    [(1, 5), (5, 3), (4, 0), (3, 0), (2, 4), (0, 0)],
    [(1, 7), (5, 2), (4, 2), (3, 1), (2, 0), (0, 0)],
    [(1, 6), (5, 2), (4, 2), (3, 0), (2, 2), (0, 0)],
    [(1, 6), (5, 2), (4, 1), (3, 2), (2, 1), (0, 0)],
    [(1, 5), (5, 2), (4, 1), (3, 1), (2, 3), (0, 0)],
    [(1, 4), (5, 2), (4, 1), (3, 0), (2, 5), (0, 0)],
    [(1, 6), (5, 2), (4, 0), (3, 4), (2, 0), (0, 0)],
    [(1, 5), (5, 2), (4, 0), (3, 3), (2, 2), (0, 0)],
    [(1, 4), (5, 2), (4, 0), (3, 2), (2, 4), (0, 0)],
    [(1, 3), (5, 2), (4, 0), (3, 1), (2, 6), (0, 0)],
    [(1, 2), (5, 2), (4, 0), (3, 0), (2, 8), (0, 0)],
    [(1, 7), (5, 1), (4, 4), (3, 0), (2, 0), (0, 0)],
    [(1, 6), (5, 1), (4, 3), (3, 1), (2, 1), (0, 0)],
    [(1, 5), (5, 1), (4, 3), (3, 0), (2, 3), (0, 0)],
    [(1, 6), (5, 1), (4, 2), (3, 3), (2, 0), (0, 0)],
    [(1, 5), (5, 1), (4, 2), (3, 2), (2, 2), (0, 0)],
    [(1, 4), (5, 1), (4, 2), (3, 1), (2, 4), (0, 0)],
    [(1, 3), (5, 1), (4, 2), (3, 0), (2, 6), (0, 0)],
    [(1, 5), (5, 1), (4, 1), (3, 4), (2, 1), (0, 0)],
    [(1, 4), (5, 1), (4, 1), (3, 3), (2, 3), (0, 0)],
    [(1, 3), (5, 1), (4, 1), (3, 2), (2, 5), (0, 0)],
    [(1, 2), (5, 1), (4, 1), (3, 1), (2, 7), (0, 0)],
    [(1, 1), (5, 1), (4, 1), (3, 0), (2, 9), (0, 0)],
    [(1, 5), (5, 1), (4, 0), (3, 6), (2, 0), (0, 0)],
    [(1, 4), (5, 1), (4, 0), (3, 5), (2, 2), (0, 0)],
    [(1, 3), (5, 1), (4, 0), (3, 4), (2, 4), (0, 0)],
    [(1, 2), (5, 1), (4, 0), (3, 3), (2, 6), (0, 0)],
    [(1, 1), (5, 1), (4, 0), (3, 2), (2, 8), (0, 0)],
    [(1, 0), (5, 1), (4, 0), (3, 1), (2, 10), (0, 0)]]) v hv)

theorem cU12D6 : ∀ v ∈ (vecs 4 12 26 0).filter (okv 6 true),
    Cert 12 listL12 (leafRule 12) false v := fun v hv =>
  (forall_cons_append (certs_of_gens cU12D6_1)
    (certs_of_gens cU12D6_2)) v
  ((by decide +kernel : ∀ v ∈ (vecs 4 12 26 0).filter (okv 6 true), v ∈
    [[(1, 9), (6, 2), (5, 1), (4, 0), (3, 0), (2, 0), (0, 0)],
    [(1, 8), (6, 2), (5, 0), (4, 1), (3, 0), (2, 1), (0, 0)],
    [(1, 8), (6, 2), (5, 0), (4, 0), (3, 2), (2, 0), (0, 0)],
    [(1, 7), (6, 2), (5, 0), (4, 0), (3, 1), (2, 2), (0, 0)],
    [(1, 6), (6, 2), (5, 0), (4, 0), (3, 0), (2, 4), (0, 0)],
    [(1, 8), (6, 1), (5, 2), (4, 0), (3, 0), (2, 1), (0, 0)],
    [(1, 8), (6, 1), (5, 1), (4, 1), (3, 1), (2, 0), (0, 0)],
    [(1, 7), (6, 1), (5, 1), (4, 1), (3, 0), (2, 2), (0, 0)],
    [(1, 7), (6, 1), (5, 1), (4, 0), (3, 2), (2, 1), (0, 0)],
    [(1, 6), (6, 1), (5, 1), (4, 0), (3, 1), (2, 3), (0, 0)],
    [(1, 5), (6, 1), (5, 1), (4, 0), (3, 0), (2, 5), (0, 0)],
    [(1, 8), (6, 1), (5, 0), (4, 3), (3, 0), (2, 0), (0, 0)],
    [(1, 7), (6, 1), (5, 0), (4, 2), (3, 1), (2, 1), (0, 0)],
    [(1, 6), (6, 1), (5, 0), (4, 2), (3, 0), (2, 3), (0, 0)],
    [(1, 7), (6, 1), (5, 0), (4, 1), (3, 3), (2, 0), (0, 0)],
    [(1, 6), (6, 1), (5, 0), (4, 1), (3, 2), (2, 2), (0, 0)],
    [(1, 5), (6, 1), (5, 0), (4, 1), (3, 1), (2, 4), (0, 0)],
    [(1, 4), (6, 1), (5, 0), (4, 1), (3, 0), (2, 6), (0, 0)],
    [(1, 6), (6, 1), (5, 0), (4, 0), (3, 4), (2, 1), (0, 0)],
    [(1, 5), (6, 1), (5, 0), (4, 0), (3, 3), (2, 3), (0, 0)],
    [(1, 4), (6, 1), (5, 0), (4, 0), (3, 2), (2, 5), (0, 0)]] ++
    ([[(1, 3), (6, 1), (5, 0), (4, 0), (3, 1), (2, 7), (0, 0)],
    [(1, 2), (6, 1), (5, 0), (4, 0), (3, 0), (2, 9), (0, 0)]])) v hv)

theorem cU12D7 : ∀ v ∈ (vecs 5 12 24 0).filter (okv 7 true),
    Cert 12 listL12 (leafRule 12) false v := fun v hv =>
  (certs_of_gens cU12D7_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 5 12 24 0).filter (okv 7 true), v ∈
    [[(1, 10), (7, 2), (6, 0), (5, 0), (4, 0), (3, 0), (2, 0), (0, 0)],
    [(1, 9), (7, 1), (6, 1), (5, 0), (4, 0), (3, 0), (2, 1), (0, 0)],
    [(1, 9), (7, 1), (6, 0), (5, 1), (4, 0), (3, 1), (2, 0), (0, 0)],
    [(1, 8), (7, 1), (6, 0), (5, 1), (4, 0), (3, 0), (2, 2), (0, 0)],
    [(1, 9), (7, 1), (6, 0), (5, 0), (4, 2), (3, 0), (2, 0), (0, 0)],
    [(1, 8), (7, 1), (6, 0), (5, 0), (4, 1), (3, 1), (2, 1), (0, 0)],
    [(1, 7), (7, 1), (6, 0), (5, 0), (4, 1), (3, 0), (2, 3), (0, 0)],
    [(1, 8), (7, 1), (6, 0), (5, 0), (4, 0), (3, 3), (2, 0), (0, 0)],
    [(1, 7), (7, 1), (6, 0), (5, 0), (4, 0), (3, 2), (2, 2), (0, 0)],
    [(1, 6), (7, 1), (6, 0), (5, 0), (4, 0), (3, 1), (2, 4), (0, 0)],
    [(1, 5), (7, 1), (6, 0), (5, 0), (4, 0), (3, 0), (2, 6), (0, 0)]]) v hv)

theorem cU12D8 : ∀ v ∈ (vecs 6 12 22 0).filter (okv 8 true),
    Cert 12 listL12 (leafRule 12) false v := fun v hv =>
  (certs_of_gens cU12D8_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 6 12 22 0).filter (okv 8 true), v ∈
    [[(1, 10), (8, 1), (7, 0), (6, 0), (5, 0), (4, 1), (3, 0), (2, 0), (0, 0)],
    [(1, 9), (8, 1), (7, 0), (6, 0), (5, 0), (4, 0), (3, 1), (2, 1), (0, 0)],
    [(1, 8), (8, 1), (7, 0), (6, 0), (5, 0), (4, 0), (3, 0), (2, 3), (0, 0)]]) v hv)

theorem cDT12L : DescCert 12 listL12
    ⟨4, 15, 19, true, 0, prs12⟩ listT12 :=
  descCert_of_descends cDT12L_1

theorem cX12 : ExtCert 12 listL12
    ⟨4, 15, 19, true, 0, prs12⟩ 11 (subs 11 1) listL11 :=
  forall_cons_append (extCert_of_exts cX12_1)
    (forall_cons_append (extCert_of_exts cX12_2)
    (forall_cons_append (extCert_of_exts cX12_3)
    (forall_cons_append (extCert_of_exts cX12_4)
    (extCert_of_exts cX12_5))))

theorem cX13 : ExtCert 13 []
    ⟨4, 16, 20, true, 0, prs13⟩ 12 (subs 12 1) listL12 :=
  extCert_of_exts cX13_1

theorem cU13D4 : ∀ v ∈ (vecs 2 13 32 0).filter (okv 4 false),
    Cert 13 [] (leafRule 13) true v := fun v hv =>
  (forall_cons_append (certs_of_gens cU13D4_1)
    (forall_cons_append (certs_of_gens cU13D4_2)
    (certs_of_parts 3 12 (by norm_num) (by
      intro r hr
      interval_cases r
      · exact ⟨_, _, cU13D4_3⟩
      · exact ⟨_, _, cU13D4_4⟩
      · exact ⟨_, _, cU13D4_5⟩
      · exact ⟨_, _, cU13D4_6⟩
      · exact ⟨_, _, cU13D4_7⟩
      · exact ⟨_, _, cU13D4_8⟩
      · exact ⟨_, _, cU13D4_9⟩
      · exact ⟨_, _, cU13D4_10⟩
      · exact ⟨_, _, cU13D4_11⟩
      · exact ⟨_, _, cU13D4_12⟩
      · exact ⟨_, _, cU13D4_13⟩
      · exact ⟨_, _, cU13D4_14⟩)))) v
  ((by decide +kernel : ∀ v ∈ (vecs 2 13 32 0).filter (okv 4 false), v ∈
    [[(1, 0), (4, 3), (3, 0), (2, 10), (0, 0)]] ++
    ([[(1, 0), (4, 2), (3, 2), (2, 9), (0, 0)]] ++
    ([[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]]))) v hv)

theorem cU13D5 : ∀ v ∈ (vecs 3 13 30 0).filter (okv 5 false),
    Cert 13 [] (leafRule 13) false v := fun v hv =>
  (certs_of_gens cU13D5_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 3 13 30 0).filter (okv 5 false), v ∈
    [[(1, 0), (5, 1), (4, 0), (3, 1), (2, 11), (0, 0)]]) v hv)

theorem cU14D4 : ∀ v ∈ (vecs 2 14 34 0).filter (okv 4 false),
    Cert 14 [] (leafRule 14) true v := fun v hv =>
  (forall_cons_append (certs_of_gens cU14D4_1)
    (forall_cons_append (certs_of_parts 3 2 (by norm_num) (by
      intro r hr
      interval_cases r
      · exact ⟨_, _, cU14D4_2⟩
      · exact ⟨_, _, cU14D4_3⟩))
    (certs_of_parts 4 23 (by norm_num) (by
      intro r hr
      interval_cases r
      · exact ⟨_, _, cU14D4_4⟩
      · exact ⟨_, _, cU14D4_5⟩
      · exact ⟨_, _, cU14D4_6⟩
      · exact ⟨_, _, cU14D4_7⟩
      · exact ⟨_, _, cU14D4_8⟩
      · exact ⟨_, _, cU14D4_9⟩
      · exact ⟨_, _, cU14D4_10⟩
      · exact ⟨_, _, cU14D4_11⟩
      · exact ⟨_, _, cU14D4_12⟩
      · exact ⟨_, _, cU14D4_13⟩
      · exact ⟨_, _, cU14D4_14⟩
      · exact ⟨_, _, cU14D4_15⟩
      · exact ⟨_, _, cU14D4_16⟩
      · exact ⟨_, _, cU14D4_17⟩
      · exact ⟨_, _, cU14D4_18⟩
      · exact ⟨_, _, cU14D4_19⟩
      · exact ⟨_, _, cU14D4_20⟩
      · exact ⟨_, _, cU14D4_21⟩
      · exact ⟨_, _, cU14D4_22⟩
      · exact ⟨_, _, cU14D4_23⟩
      · exact ⟨_, _, cU14D4_24⟩
      · exact ⟨_, _, cU14D4_25⟩
      · exact ⟨_, _, cU14D4_26⟩)))) v
  ((by decide +kernel : ∀ v ∈ (vecs 2 14 34 0).filter (okv 4 false), v ∈
    [[(1, 0), (4, 3), (3, 0), (2, 11), (0, 0)]] ++
    ([[(1, 0), (4, 2), (3, 2), (2, 10), (0, 0)]] ++
    ([[(1, 0), (4, 1), (3, 4), (2, 9), (0, 0)]]))) v hv)

theorem cU14D5 : ∀ v ∈ (vecs 3 14 32 0).filter (okv 5 false),
    Cert 14 [] (leafRule 14) false v := fun v hv =>
  (certs_of_gens cU14D5_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 3 14 32 0).filter (okv 5 false), v ∈
    [[(1, 0), (5, 1), (4, 0), (3, 1), (2, 12), (0, 0)]]) v hv)

theorem cU14D7 : ∀ v ∈ (vecs 5 14 28 0).filter (okv 7 true),
    Cert 14 [] (leafRule 14) false v := fun v hv =>
  (forall_cons_append (certs_of_gens cU14D7_1)
    (forall_cons_append (certs_of_gens cU14D7_2)
    (certs_of_gens cU14D7_3))) v
  ((by decide +kernel : ∀ v ∈ (vecs 5 14 28 0).filter (okv 7 true), v ∈
    [[(1, 11), (7, 2), (6, 0), (5, 0), (4, 0), (3, 1), (2, 0), (0, 0)]] ++
    ([[(1, 10), (7, 2), (6, 0), (5, 0), (4, 0), (3, 0), (2, 2), (0, 0)]] ++
    ([[(1, 11), (7, 1), (6, 1), (5, 0), (4, 1), (3, 0), (2, 0), (0, 0)],
    [(1, 10), (7, 1), (6, 1), (5, 0), (4, 0), (3, 1), (2, 1), (0, 0)],
    [(1, 9), (7, 1), (6, 1), (5, 0), (4, 0), (3, 0), (2, 3), (0, 0)],
    [(1, 11), (7, 1), (6, 0), (5, 2), (4, 0), (3, 0), (2, 0), (0, 0)],
    [(1, 10), (7, 1), (6, 0), (5, 1), (4, 1), (3, 0), (2, 1), (0, 0)],
    [(1, 10), (7, 1), (6, 0), (5, 1), (4, 0), (3, 2), (2, 0), (0, 0)],
    [(1, 9), (7, 1), (6, 0), (5, 1), (4, 0), (3, 1), (2, 2), (0, 0)],
    [(1, 8), (7, 1), (6, 0), (5, 1), (4, 0), (3, 0), (2, 4), (0, 0)],
    [(1, 10), (7, 1), (6, 0), (5, 0), (4, 2), (3, 1), (2, 0), (0, 0)],
    [(1, 9), (7, 1), (6, 0), (5, 0), (4, 2), (3, 0), (2, 2), (0, 0)],
    [(1, 9), (7, 1), (6, 0), (5, 0), (4, 1), (3, 2), (2, 1), (0, 0)],
    [(1, 8), (7, 1), (6, 0), (5, 0), (4, 1), (3, 1), (2, 3), (0, 0)],
    [(1, 7), (7, 1), (6, 0), (5, 0), (4, 1), (3, 0), (2, 5), (0, 0)],
    [(1, 9), (7, 1), (6, 0), (5, 0), (4, 0), (3, 4), (2, 0), (0, 0)],
    [(1, 8), (7, 1), (6, 0), (5, 0), (4, 0), (3, 3), (2, 2), (0, 0)],
    [(1, 7), (7, 1), (6, 0), (5, 0), (4, 0), (3, 2), (2, 4), (0, 0)],
    [(1, 6), (7, 1), (6, 0), (5, 0), (4, 0), (3, 1), (2, 6), (0, 0)],
    [(1, 5), (7, 1), (6, 0), (5, 0), (4, 0), (3, 0), (2, 8), (0, 0)]]))) v hv)

theorem cU14D8 : ∀ v ∈ (vecs 6 14 26 0).filter (okv 8 true),
    Cert 14 [] (leafRule 14) false v := fun v hv =>
  (certs_of_gens cU14D8_1) v
  ((by decide +kernel : ∀ v ∈ (vecs 6 14 26 0).filter (okv 8 true), v ∈
    [[(1, 12), (8, 1), (7, 0), (6, 1), (5, 0), (4, 0), (3, 0), (2, 0), (0, 0)],
    [(1, 11), (8, 1), (7, 0), (6, 0), (5, 1), (4, 0), (3, 0), (2, 1), (0, 0)],
    [(1, 11), (8, 1), (7, 0), (6, 0), (5, 0), (4, 1), (3, 1), (2, 0), (0, 0)],
    [(1, 10), (8, 1), (7, 0), (6, 0), (5, 0), (4, 1), (3, 0), (2, 2), (0, 0)],
    [(1, 10), (8, 1), (7, 0), (6, 0), (5, 0), (4, 0), (3, 2), (2, 1), (0, 0)],
    [(1, 9), (8, 1), (7, 0), (6, 0), (5, 0), (4, 0), (3, 1), (2, 3), (0, 0)],
    [(1, 8), (8, 1), (7, 0), (6, 0), (5, 0), (4, 0), (3, 0), (2, 5), (0, 0)]]) v hv)

theorem cDL9 : DescCert 9 []
    ⟨4, 8, 0, true, 0, prs9⟩ listL9 :=
  forall_cons_append (descCert_of_descends cDL9_1)
    (forall_cons_append (descCert_of_descends cDL9_2)
    (forall_cons_append (descCert_of_descends cDL9_3)
    (forall_cons_append (descCert_of_descends cDL9_4)
    (descCert_of_descends cDL9_5))))

theorem cDL10 : DescCert 10 []
    ⟨4, 11, 14, true, 0, prs10⟩ listL10 :=
  forall_cons_append (descCert_of_descends cDL10_1)
    (forall_cons_append (descCert_of_descends cDL10_2)
    (forall_cons_append (descCert_of_descends cDL10_3)
    (forall_cons_append (descCert_of_descends cDL10_4)
    (descCert_of_descends cDL10_5))))

theorem cDL11 : DescCert 11 []
    ⟨4, 12, 15, true, 0, prs11⟩ listL11 :=
  forall_cons_append (descCert_of_descends cDL11_1)
    (forall_cons_append (descCert_of_descends cDL11_2)
    (forall_cons_append (descCert_of_descends cDL11_3)
    (forall_cons_append (descCert_of_descends cDL11_4)
    (descCert_of_descends cDL11_5))))

theorem cDL12 : DescCert 12 []
    ⟨4, 14, 18, true, 0, prs12⟩ listL12 :=
  descCert_of_descends cDL12_1

theorem cV8 : ∀ v ∈ (List.range 9).flatMap (vecs 2 8 14),
    Cert 8 listN8 free false v := fun v hv =>
  (certs_of_gens cV8_1) v
  ((by decide +kernel : ∀ v ∈ (List.range 9).flatMap (vecs 2 8 14), v ∈
    [[(1, 0), (4, 3), (3, 0), (2, 1), (0, 4)],
    [(1, 2), (4, 3), (3, 0), (2, 0), (0, 3)],
    [(1, 0), (4, 2), (3, 2), (2, 0), (0, 4)],
    [(1, 1), (4, 2), (3, 1), (2, 1), (0, 3)],
    [(1, 3), (4, 2), (3, 1), (2, 0), (0, 2)],
    [(1, 0), (4, 2), (3, 0), (2, 3), (0, 3)],
    [(1, 2), (4, 2), (3, 0), (2, 2), (0, 2)],
    [(1, 4), (4, 2), (3, 0), (2, 1), (0, 1)],
    [(1, 6), (4, 2), (3, 0), (2, 0), (0, 0)],
    [(1, 1), (4, 1), (3, 3), (2, 0), (0, 3)],
    [(1, 0), (4, 1), (3, 2), (2, 2), (0, 3)],
    [(1, 2), (4, 1), (3, 2), (2, 1), (0, 2)],
    [(1, 4), (4, 1), (3, 2), (2, 0), (0, 1)],
    [(1, 1), (4, 1), (3, 1), (2, 3), (0, 2)],
    [(1, 3), (4, 1), (3, 1), (2, 2), (0, 1)],
    [(1, 5), (4, 1), (3, 1), (2, 1), (0, 0)],
    [(1, 0), (4, 1), (3, 0), (2, 5), (0, 2)],
    [(1, 2), (4, 1), (3, 0), (2, 4), (0, 1)],
    [(1, 4), (4, 1), (3, 0), (2, 3), (0, 0)],
    [(1, 0), (4, 0), (3, 4), (2, 1), (0, 3)],
    [(1, 2), (4, 0), (3, 4), (2, 0), (0, 2)],
    [(1, 1), (4, 0), (3, 3), (2, 2), (0, 2)],
    [(1, 3), (4, 0), (3, 3), (2, 1), (0, 1)],
    [(1, 5), (4, 0), (3, 3), (2, 0), (0, 0)],
    [(1, 0), (4, 0), (3, 2), (2, 4), (0, 2)],
    [(1, 2), (4, 0), (3, 2), (2, 3), (0, 1)],
    [(1, 4), (4, 0), (3, 2), (2, 2), (0, 0)],
    [(1, 1), (4, 0), (3, 1), (2, 5), (0, 1)],
    [(1, 3), (4, 0), (3, 1), (2, 4), (0, 0)],
    [(1, 0), (4, 0), (3, 0), (2, 7), (0, 1)],
    [(1, 2), (4, 0), (3, 0), (2, 6), (0, 0)]]) v hv)

theorem cX8 : ExtCert 10 []
    ⟨4, 11, 14, false, 0, prs10⟩ 9 (subs 8 4) listM8 :=
  extCert_of_exts cX8_1

theorem cX14K : ExtCert 14 []
    ⟨4, 17, 21, true, 0, prs14⟩ 13 (subs 13 4) listK13 :=
  extCert_of_exts cX14K_1

end ZakSelfEmbedding
