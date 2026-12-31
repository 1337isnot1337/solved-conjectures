import WildSectorCatalogue
import Mathlib.Tactic.FinCases

/-! # Reference rows 46 through 50, numbered from zero -/

namespace WildExchange.Sectors.Rows
open Cyclic

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000000

private def hints46 (i : Block) : ℕ :=
  [1,1,0xadfa,0xad8c,0xb5b6,0xbade,1,0xab66,0xb08e,0xb322,0xb84a][i.val]?.getD 0

private theorem accepts46 (k : Block) :
    run (rep 46) 15 (secondTest 46) k (hints46 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered46 : Covered 46 :=
  certified (j := 46) hints46 accepts46

private def hints47 (i : Block) : ℕ :=
  [1,
   1,
   0x42e4810101c2373007f00de1b9e03909e38dc70b3a03ec9ec059f0b2e37406e405a0648c037007c0dc0,
   0x42dc13d61ba8041407985b5279e16f42ce33fe01f44f249eb93c80b3016782cb00f9278a16b86e180f5,
   0x810a0b783718083810301da04302cd85b0921816649e305b927b237442d980ef,
   0x10b5203a00754c0e01d2038c07805b40216166807b05af1b92037407100ec01ce03c86e705a8,
   0x407e8104021a16e86e90dc4020c16f89e50dc10204039407005b71b964f542d18109543816ec6e98dc5,
   1,
   0x10b9403fc9e705c20b8016b09e885a10b9004482d2810f0b6404002e185c598f817102d880ee,
   0x49e985c70b564f5181001112798172c9e205a6022016b42d10108021c4f2c6e105a41baa16d807a13d0,
   0xc60a279a17302d385c127a417182df80e60b5403ac07880f71b94373406f80fc][i.val]?.getD 0

private theorem accepts47 (k : Block) :
    run (rep 47) 15 (secondTest 47) k (hints47 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered47 : Covered 47 :=
  certified (j := 47) hints47 accepts47

private def hints48 (i : Block) : ℕ :=
  [1,
   1,
   0x434301c4038c4bd033f8eaa03941a2434712f70d183a9433c01bc25de4be00e592f069b41a489740672,
   0x81ee0d4e07a075881c80d481a6c97e01cd03a03a7833a01d78dcc1a549758676,
   0x40f006a025dc3a700dc81d61d503ab033d8ea455f019dc0e881bd25f219cc75581d91d4606fc0dd867a,
   0x47578ea162d41a2c0e00e9d03a43a9c0e481d803984bc4344068d0d143ab897b0698037007540e78ea0,
   0x40ed06a11d524be834b12ec0d504ba40e286871d4c077c35181dc0d3e19f834d12f303babd1097d92ed,
   0x103c807a43528e9f0386071c34001e20d2007b434281e7966407980ea01e50d4c3ac00e981ce,
   1,
   0x103d61a0834e86830d261a525d001c203bc076c35106970d3c4ba833e81c10d321a7097e8675,
   0xc9e803d81a100f5068103c61a4475112f203c206e8756867c037c4bd43478679][i.val]?.getD 0

private theorem accepts48 (k : Block) :
    run (rep 48) 15 (secondTest 48) k (hints48 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered48 : Covered 48 :=
  certified (j := 48) hints48 accepts48

private def hints49 (i : Block) : ℕ :=
  [1,
   1,
   0x5408a2d1502ca05140122e245bcf941f3028057930f281e4f3cc34ff28b7de4b376e45a4a0393fb22ce,
   0x17972f95de63bcb45044a069e53bcc27946a075e57be597992f32a11627f87990f2d5e6227f7,
   0x5e60bc9d7cc48b694053e4e7962a011f293e5f87c8f27de4cbc975006f945e5e27fd7cbc8b594043cad,
   0x5f2abe5c86eca07116ba809795cf98de62be587948a079e58281b7950a065e533e5445b2f289f2dbccc,
   0xbcbd7c9ef269411bcb645a6f98541027ff4ff6f30116ea82c502ef271e59b1d8,
   0xbcba7cb4f32d167a80c500cf2e1409a82550028b854153ca15dacf959e54bcc6,
   0x1501ea055170281099d4a0a541428277956f2a9403a2d05056a099e4dbcac5048a085405bcb2,
   1,
   0x5d383cbf45aa8b71e5da80d797c8b5140027fc5030f97516c3ca5503ef2dd16dbe534ffca049171a7fa][i.val]?.getD 0

private theorem accepts49 (k : Block) :
    run (rep 49) 15 (secondTest 49) k (hints49 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered49 : Covered 49 :=
  certified (j := 49) hints49 accepts49

private def hints50 (i : Block) : ℕ :=
  [1,1,0xba02,0xc97a,0xc678,0xb7dc,0xb700,0xc754,0xc89e,0xb926,1][i.val]?.getD 0

private theorem accepts50 (k : Block) :
    run (rep 50) 15 (secondTest 50) k (hints50 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered50 : Covered 50 :=
  certified (j := 50) hints50 accepts50

end WildExchange.Sectors.Rows
