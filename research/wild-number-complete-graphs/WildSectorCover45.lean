import WildSectorCatalogue
import Mathlib.Tactic.FinCases

/-! # Reference rows 40 through 45, numbered from zero -/

namespace WildExchange.Sectors.Rows
open Cyclic

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000000

private theorem accepts40 (k : Block) :
    run (rep 40) 15 (secondTest 40) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered40 : Covered 40 :=
  certified (j := 40) (fun _ => 1) accepts40

private theorem accepts41 (k : Block) :
    run (rep 41) 15 (secondTest 41) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered41 : Covered 41 :=
  certified (j := 41) (fun _ => 1) accepts41

private def hints42 (i : Block) : ℕ :=
  [1,1,1,0x9f6a,0x98f7,1,0x276ad0249b81,1,0x4d54181d,1,0x9cd4][i.val]?.getD 0

private theorem accepts42 (k : Block) :
    run (rep 42) 15 (secondTest 42) k (hints42 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered42 : Covered 42 :=
  certified (j := 42) hints42 accepts42

private def hints43 (i : Block) : ℕ :=
  [1,
   1,
   0x50589881181c24b44990c39312482d0495892f311c302849b090c1824623c605aa8a310424a4c3f0906,
   1,
   0x11834244c60f89343114248861f09151234243c61a0916122e246203a0909121c621860a8926,
   0xc308310e247048a0c351232241c607890b3112248505e0c11185230bc61ea0a9,
   0x8c16126a308048d9883181824a84970933311a82e04890c19415a302460f2c42,
   0x4c3fa0b2187424dd0558c2e182624f061c0c3c127282e860e09243122d521059a0a8127430a905e8c36,
   0x505a892c181062406130c23185082bc48f20b64160247e2ce1880182882b04928c21181a82e460d8923,
   0x1126230b44938c321867038860c0c31185630dc61d89384176307449d8c17122230c10550c10,
   0x64180c25310a62304940c2c184e309105b8920184462110571888123a2420c4589101214624c498090d][i.val]?.getD 0

private theorem accepts43 (k : Block) :
    run (rep 43) 15 (secondTest 43) k (hints43 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered43 : Covered 43 :=
  certified (j := 43) hints43 accepts43

private def hints44 (i : Block) : ℕ :=
  [1,
   1,
   0x885d16a25e9442c883e3fba5eb45970835169021005a588425a3c2d385961fcc,
   0x110c02d70ff00b4416b42cf041c0b4010762d845b141be16942d8042b0b4910822d545af9fd4,
   1,
   0x11672211842a08488534211c5a60843165a20fc41a0b4710605ed459c08451094213842997a8,
   0x4fea8b5d10782d1459e8b41107220c85a19fdf2f622cec5ac9fd72f582cfc41b9fd13fb07f49a36083a,
   0x45ad88573f9a5e985981fdc105c2cd4599082b2f542134bd9885f10a52958bdb97a716665ed84278855,
   0x45a7885e10b45eb841b0b533fa02170bd18b5710a22d40bd797a4535c212c42c17ab3fb22cf841e97b2,
   0xc52e16a82130428082f2f687f4c5af0b372f522ce8424884410542d58ff08b58,
   0x63e11fdb3f9e20b442d8b4d2f607f68fe70b31166c20b059a1fd6168c20ccbd10b4210622d48fef0b2f][i.val]?.getD 0

private theorem accepts44 (k : Block) :
    run (rep 44) 15 (secondTest 44) k (hints44 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered44 : Covered 44 :=
  certified (j := 44) hints44 accepts44

private def hints45 (i : Block) : ℕ :=
  [1,
   1,
   0xa2004e429ccdddf27384e84ef39decbf3c778aef51dddbf2a5f649c6d39da1f6,
   0x5101bf334e54ef0ddefbbba4e589cbdde0bf2c77a69cb62293f3e7e68ef69f9ebbbf7e749c79deea1f3,
   0x177ac9d21df2415077b0ef5d3973bc077a0fceddef272b7788ef55f95bbcf4e8eef493983be3,
   1,
   0x50fa27257784fcfd39e3bc64e9488093a0a74e440afcc9de6a7294e989d410fdbbc9440c87f1de53994,
   0x14e3887dd39a273977789d110ffa73e4e40ef85393a73277b6efad39bcac44e6ceef539aa73f,
   0xa1fa7e70fcb9df53bc865689ce9df13bec4e50881dde5a7264e969d3d398bbe5,
   0x5391bbe777d2efbdf9827247e631301f9b3f3977daef3138ebbdc43e4fcd5de3a74d4e3e8811df03f2d,
   0x5b493be643fc87e5df43bf04e34fcdddf73f2f43fa87e13a2a74043ea9cf53a3274977a288053912743][i.val]?.getD 0

private theorem accepts45 (k : Block) :
    run (rep 45) 15 (secondTest 45) k (hints45 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered45 : Covered 45 :=
  certified (j := 45) hints45 accepts45

end WildExchange.Sectors.Rows
