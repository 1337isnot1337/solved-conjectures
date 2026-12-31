import WildSwitchData
import Mathlib.Tactic.FinCases

/-!
# Checking all pairs

First verify the table of all block labels against the two actual moves
for each index. Split the upper triangle of colour pairs into short
rows to control the memory needed for kernel reduction. Each entry checks
both the coverage of the alternating walks and the price inequality for
every choice on them.
-/

namespace WildExchange.Bundle
open Example

-- Each digit gives a block label from 0 through 11.
-- In row x, the lowest digit belongs to layout 0.
private def record (x : Vertex) : ℕ :=
  match x.val with
  |  0 => 0x2222222222222222222222222222222222222222222222222220222222222222222202222222222200922222222222222220622222222222222222222222222022222222222222222222222222222022222222222222222022222222222222222222
  |  1 => 0x0333333333333333333333333a333333333333333333333339a3333333333333333633333333333433333333333333333333333333333333333333333333333333333333333333333333333333333333333333333933333333333333033333033333
  |  2 => 0x8888888888888888888888888888888888888888888888885888888888888888888888888888886888888888888588888888888888888888885888888888888888888888888886a88888888888888888888688888888888888888888888888888888
  |  3 => 0xaaaaaaaaaaaaaaaaaaaaaaaa7aaaaa31aaaa67aaaaaaaa96aaaaaaaaaaaaaaaaaa6aaaaaaaaaa5aaaaaaaaaaaaaaaaaaa50aaaaaaaaaaaaaa5aaaaaaaaaa557aaaaaaaaaaaaa0a8aaaaaaaaaaa549aaaaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaa
  |  4 => 0x999999999999999999999999999999999999999999999999999999999999999999999999999999999929999999999999999959999999999519999999999999999999999999999999999999999169a999995999999999999999999999651999999999
  |  5 => 0x0070050580050400000055550000050000025000000001050002052366600000070000000005500602000000663000000000000000000000000000000536020000000007237705000000006610000200060000063600060000000056060000030003
  |  6 => 0x44444454446444444444444644444444444444444444444444444444445444446444444444444444444444454444444444444444444444444444444404444444444444444444444444445644444a444444444444444464444444a644444444444444
  |  7 => 0x6666666456666666666867646666636566556666665471666656663660066665466656657835666666666626666666777656666666654916666666676566566666666076656666666668666665966666566666566665666666656656966660666666
  |  8 => 0x7777777777777777777776777777777777777a777777677777777777777777a7707777777777777777777777777777776777777777a7777777777776777777a777777767770077777777777777777777777777775777777777777777777777577777
  |  9 => 0x3333333333333333333333333333333333333333333333333333336353333333333533333363333333333133330333333333333333333333363333333333333333336333303333333333333333333336333333330353353333333333333333303330
  | 10 => 0x1111111111111111111111111111111111911111111116111111161111111111111111111111111111111311111111111111111115111111911111111115111111111111111111111111111119111161a11116111111111111611111119111111111
  | 11 => 0x1111111111111111111111111111111a11111111101110111111111111111111111111101111111111115111111111111111111111111161111111111111111111111111111111111111111101111111111110111119111111111111111111111111
  | 12 => 0x444446444444404445a4446444444444444444444444444444444444444446444444446444444443444444444444464444444444a44444444444444444444444440a4444444444444444444444444444444444444444444444444444444464444404
  | 13 => 0x65569666666665659066a6466666566669666566056666566066666666665466666666666666668666600660666956666666609766666566630666066606666565563666666666665006066666666563666606656606466660666466666046666666
  | 14 => 0x366a64066745a65666666666555566560666a6676666666a066661660560665665a366466666a66056666a66006664666066266607566669a665aa565660665656660660566658500666640056666616606861606066605566165660606666665556
  | 15 => 0x95959999995959999959999999aa999959999999999999999999999999999994999999999999999999999999999999999999999999999699999599999999999999999999999999999999999999999999939599999399999999999999999999995599
  | 16 => 0x4444444644444444444444444444444444444444444644444444444444444449444444444444444444454444444444444444444444446444444444444444444444444444444444444444444444444444444444444444444444444444444444444444
  | 17 => 0x2222222222222222222222222222222222222222222222222222222222222222222220222222222225222222222222222222222222222222222222222222222222222222222222222222222222225222222222222222222202222222222522222222
  | 18 => 0xaaaaaaaaaaaa6aaaaaaa6aaaaa99aaaaaaaaaaa5aaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa6aaaaaaaaaa0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa1aaaaaaaaaaaaaaaaaaa4aaaaaaaaaaaaaaa
  | 19 => 0xaaa65aaaa5aaaa7aaa4aaaaaa3aaaaaaaaaaaaaaaaaaaaaaaa3aaaaaaaaaaa7aaaaaaaaaaaaa6aaaaa5aa6aaaaaaaaaaaaaaaaaa4a7aaaaa6aaa6aaaaaaaaaaaaaa4aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 20 => 0x00000060000000050005000000000000600000006180000060000005000080005000220155000050000060500000200550a2000060020000000050004060000200456656000500000005000500050050009001000000500255000005305006300040
  | 21 => 0x8888888888888888588688888888888888888888880888888888888888880888888888888688888888888888888888888888885888888888888888888888888888888888888888888888885888888888888888888888888888888888888888888888
  | 22 => 0x633333333333333333333333333336a333333353333333333333533033333333333333333353333333333333333333333333333333333333333333333303333333333333333333333333333333333335393333333333333333333333333333333333
  | 23 => 0x2222222222222222222222222222222222202222222222222225220222222222222222222222222222222262222202222225222222202222222222222222202222222222022222222222222222222222222252222222222222222222222222222222
  | 24 => 0x1111111111111111111111111111111111111111511111111111111111111111111115111111111111111111111111111111111111111111111111111111111111111111111111111151111111111111111111111111111111111111111111111111
  | 25 => 0x555555555555556555505550655655655855555a1555a5505555555055585555055551050536090555555505585555055a555580555555595a56555566515a5550555505555560655510455065a52505559955667555056655506055555250759665
  | 26 => 0x77777777767777a777777777a777777777777777777777777777777777777777777777776777777777777777777777667777777677777777777777777777777777777770777777777777777777777777777777777777777777777777777777777777
  | 27 => 0x9999699999999999699999999999899996199999999999a99399999999999999995999999999959999999999599699999999996999999996999995999999999999999999995999959999959999999999990999999991999999999999999999999995
  | 28 => 0x30000000000000000600000000000000000000500005000006005000000605000000005000000000200600060000055006000605000050500060006500000000a50005000000a0066660600000000000000060500060000026550500000655000000
  | 29 => 0x8888888808888888888888888888988885888888888888888888888888858888888888888888888888888888858888888888888888888888888888888888888888888888888888888886888888888888888888888888888888888888888888888888
  | 30 => 0x5969504055909650849555055665655595655505566555655555355536456566559555555050555552551554955560500565575555550605555959605555a5566565555556955559655559555655555565555505555655a555065565550505575559
  | 31 => 0x5655a5556a5655565555005555555056555606355550555585620055555550555653655655555a5565a45555557855555552955551665555558505555055656556505055655055555755558555505653555525555535535500555500595555556955
  | 32 => 0x7707777777777777777777777777777777777776777777777777777777777777777777777777777777777777775777777777757776777777777777777777777777777777777777777577777777777777777777777777777777777777777777757777
  | _ => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb

def names (x : Vertex) (i : Index) : Fin 12 :=
  ⟨((record x >>> (4*i.val)) % 16) % 12, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 8000000 in
theorem same_labels : ∀ (x : Vertex) (i : Index), names x i = labels layout x i := by
  decide +kernel

private noncomputable def test (a b : Fin 33) : Bool :=
  checkPair (panels names) weight price rebate (palette.mate a) (palette.mate b)

private noncomputable def band (a : Fin 33) (k : Fin 3) : Bool :=
  (List.finRange 33).all fun b =>
    if a ≤ b ∧ b.val / 11 = k.val then test a b else true

set_option maxHeartbeats 25000000

private theorem b0_0 : band 0 0 = true := by decide +kernel
private theorem b0_1 : band 0 1 = true := by decide +kernel
private theorem b0_2 : band 0 2 = true := by decide +kernel
private theorem b1_0 : band 1 0 = true := by decide +kernel
private theorem b1_1 : band 1 1 = true := by decide +kernel
private theorem b1_2 : band 1 2 = true := by decide +kernel
private theorem b2_0 : band 2 0 = true := by decide +kernel
private theorem b2_1 : band 2 1 = true := by decide +kernel
private theorem b2_2 : band 2 2 = true := by decide +kernel
private theorem b3_0 : band 3 0 = true := by decide +kernel
private theorem b3_1 : band 3 1 = true := by decide +kernel
private theorem b3_2 : band 3 2 = true := by decide +kernel
private theorem b4_0 : band 4 0 = true := by decide +kernel
private theorem b4_1 : band 4 1 = true := by decide +kernel
private theorem b4_2 : band 4 2 = true := by decide +kernel
private theorem b5_0 : band 5 0 = true := by decide +kernel
private theorem b5_1 : band 5 1 = true := by decide +kernel
private theorem b5_2 : band 5 2 = true := by decide +kernel
private theorem b6_0 : band 6 0 = true := by decide +kernel
private theorem b6_1 : band 6 1 = true := by decide +kernel
private theorem b6_2 : band 6 2 = true := by decide +kernel
private theorem b7_0 : band 7 0 = true := by decide +kernel
private theorem b7_1 : band 7 1 = true := by decide +kernel
private theorem b7_2 : band 7 2 = true := by decide +kernel
private theorem b8_0 : band 8 0 = true := by decide +kernel
private theorem b8_1 : band 8 1 = true := by decide +kernel
private theorem b8_2 : band 8 2 = true := by decide +kernel
private theorem b9_0 : band 9 0 = true := by decide +kernel
private theorem b9_1 : band 9 1 = true := by decide +kernel
private theorem b9_2 : band 9 2 = true := by decide +kernel
private theorem b10_0 : band 10 0 = true := by decide +kernel
private theorem b10_1 : band 10 1 = true := by decide +kernel
private theorem b10_2 : band 10 2 = true := by decide +kernel
private theorem b11_0 : band 11 0 = true := by decide +kernel
private theorem b11_1 : band 11 1 = true := by decide +kernel
private theorem b11_2 : band 11 2 = true := by decide +kernel
private theorem b12_0 : band 12 0 = true := by decide +kernel
private theorem b12_1 : band 12 1 = true := by decide +kernel
private theorem b12_2 : band 12 2 = true := by decide +kernel
private theorem b13_0 : band 13 0 = true := by decide +kernel
private theorem b13_1 : band 13 1 = true := by decide +kernel
private theorem b13_2 : band 13 2 = true := by decide +kernel
private theorem b14_0 : band 14 0 = true := by decide +kernel
private theorem b14_1 : band 14 1 = true := by decide +kernel
private theorem b14_2 : band 14 2 = true := by decide +kernel
private theorem b15_0 : band 15 0 = true := by decide +kernel
private theorem b15_1 : band 15 1 = true := by decide +kernel
private theorem b15_2 : band 15 2 = true := by decide +kernel
private theorem b16_0 : band 16 0 = true := by decide +kernel
private theorem b16_1 : band 16 1 = true := by decide +kernel
private theorem b16_2 : band 16 2 = true := by decide +kernel
private theorem b17_0 : band 17 0 = true := by decide +kernel
private theorem b17_1 : band 17 1 = true := by decide +kernel
private theorem b17_2 : band 17 2 = true := by decide +kernel
private theorem b18_0 : band 18 0 = true := by decide +kernel
private theorem b18_1 : band 18 1 = true := by decide +kernel
private theorem b18_2 : band 18 2 = true := by decide +kernel
private theorem b19_0 : band 19 0 = true := by decide +kernel
private theorem b19_1 : band 19 1 = true := by decide +kernel
private theorem b19_2 : band 19 2 = true := by decide +kernel
private theorem b20_0 : band 20 0 = true := by decide +kernel
private theorem b20_1 : band 20 1 = true := by decide +kernel
private theorem b20_2 : band 20 2 = true := by decide +kernel
private theorem b21_0 : band 21 0 = true := by decide +kernel
private theorem b21_1 : band 21 1 = true := by decide +kernel
private theorem b21_2 : band 21 2 = true := by decide +kernel
private theorem b22_0 : band 22 0 = true := by decide +kernel
private theorem b22_1 : band 22 1 = true := by decide +kernel
private theorem b22_2 : band 22 2 = true := by decide +kernel
private theorem b23_0 : band 23 0 = true := by decide +kernel
private theorem b23_1 : band 23 1 = true := by decide +kernel
private theorem b23_2 : band 23 2 = true := by decide +kernel
private theorem b24_0 : band 24 0 = true := by decide +kernel
private theorem b24_1 : band 24 1 = true := by decide +kernel
private theorem b24_2 : band 24 2 = true := by decide +kernel
private theorem b25_0 : band 25 0 = true := by decide +kernel
private theorem b25_1 : band 25 1 = true := by decide +kernel
private theorem b25_2 : band 25 2 = true := by decide +kernel
private theorem b26_0 : band 26 0 = true := by decide +kernel
private theorem b26_1 : band 26 1 = true := by decide +kernel
private theorem b26_2 : band 26 2 = true := by decide +kernel
private theorem b27_0 : band 27 0 = true := by decide +kernel
private theorem b27_1 : band 27 1 = true := by decide +kernel
private theorem b27_2 : band 27 2 = true := by decide +kernel
private theorem b28_0 : band 28 0 = true := by decide +kernel
private theorem b28_1 : band 28 1 = true := by decide +kernel
private theorem b28_2 : band 28 2 = true := by decide +kernel
private theorem b29_0 : band 29 0 = true := by decide +kernel
private theorem b29_1 : band 29 1 = true := by decide +kernel
private theorem b29_2 : band 29 2 = true := by decide +kernel
private theorem b30_0 : band 30 0 = true := by decide +kernel
private theorem b30_1 : band 30 1 = true := by decide +kernel
private theorem b30_2 : band 30 2 = true := by decide +kernel
private theorem b31_0 : band 31 0 = true := by decide +kernel
private theorem b31_1 : band 31 1 = true := by decide +kernel
private theorem b31_2 : band 31 2 = true := by decide +kernel
private theorem b32_0 : band 32 0 = true := by decide +kernel
private theorem b32_1 : band 32 1 = true := by decide +kernel
private theorem b32_2 : band 32 2 = true := by decide +kernel

private theorem rows (a : Fin 33) (k : Fin 3) : band a k = true := by
  fin_cases a <;> fin_cases k
  · exact b0_0
  · exact b0_1
  · exact b0_2
  · exact b1_0
  · exact b1_1
  · exact b1_2
  · exact b2_0
  · exact b2_1
  · exact b2_2
  · exact b3_0
  · exact b3_1
  · exact b3_2
  · exact b4_0
  · exact b4_1
  · exact b4_2
  · exact b5_0
  · exact b5_1
  · exact b5_2
  · exact b6_0
  · exact b6_1
  · exact b6_2
  · exact b7_0
  · exact b7_1
  · exact b7_2
  · exact b8_0
  · exact b8_1
  · exact b8_2
  · exact b9_0
  · exact b9_1
  · exact b9_2
  · exact b10_0
  · exact b10_1
  · exact b10_2
  · exact b11_0
  · exact b11_1
  · exact b11_2
  · exact b12_0
  · exact b12_1
  · exact b12_2
  · exact b13_0
  · exact b13_1
  · exact b13_2
  · exact b14_0
  · exact b14_1
  · exact b14_2
  · exact b15_0
  · exact b15_1
  · exact b15_2
  · exact b16_0
  · exact b16_1
  · exact b16_2
  · exact b17_0
  · exact b17_1
  · exact b17_2
  · exact b18_0
  · exact b18_1
  · exact b18_2
  · exact b19_0
  · exact b19_1
  · exact b19_2
  · exact b20_0
  · exact b20_1
  · exact b20_2
  · exact b21_0
  · exact b21_1
  · exact b21_2
  · exact b22_0
  · exact b22_1
  · exact b22_2
  · exact b23_0
  · exact b23_1
  · exact b23_2
  · exact b24_0
  · exact b24_1
  · exact b24_2
  · exact b25_0
  · exact b25_1
  · exact b25_2
  · exact b26_0
  · exact b26_1
  · exact b26_2
  · exact b27_0
  · exact b27_1
  · exact b27_2
  · exact b28_0
  · exact b28_1
  · exact b28_2
  · exact b29_0
  · exact b29_1
  · exact b29_2
  · exact b30_0
  · exact b30_1
  · exact b30_2
  · exact b31_0
  · exact b31_1
  · exact b31_2
  · exact b32_0
  · exact b32_1
  · exact b32_2

theorem all_pairs (a b : Fin 33) (h : a ≤ b) :
    checkPair (panels (labels layout)) weight price rebate (palette.mate a) (palette.mate b) = true := by
  have eq : labels layout = names := funext fun x => funext fun i => (same_labels x i).symm
  rw [eq]
  let k : Fin 3 := ⟨b.val / 11,by omega⟩
  have t := rows a k
  unfold band at t
  have e := List.all_eq_true.mp t b (List.mem_finRange b)
  rw [ite_eq_left ⟨h,rfl⟩] at e
  exact e

end WildExchange.Bundle
