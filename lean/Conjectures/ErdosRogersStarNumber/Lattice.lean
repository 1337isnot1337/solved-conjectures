import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The even unimodular lattice in dimension eight

A point of the lattice is given by its doubled coordinates, which are integers of the same parity
whose sum is divisible by four. The table lists eight pairwise orthogonal vectors of squared length
four in each of 135 classes modulo twice the lattice.
-/

namespace ErdosRogersStarNumber

namespace Eight

/-- doubled coordinates -/
abbrev Pt := Fin 8 → ℤ

/-- The lattice in doubled coordinates. -/
def Lat (u : Pt) : Prop := (∀ j, (u j - u 0) % 2 = 0) ∧ (∑ j, u j) % 4 = 0

instance : DecidablePred Lat := fun u => by unfold Lat; infer_instance

theorem lat_iff (u : Pt) : Lat u ↔ ((u 1 - u 0) % 2 = 0 ∧ (u 2 - u 0) % 2 = 0 ∧
    (u 3 - u 0) % 2 = 0 ∧ (u 4 - u 0) % 2 = 0 ∧ (u 5 - u 0) % 2 = 0 ∧ (u 6 - u 0) % 2 = 0 ∧
    (u 7 - u 0) % 2 = 0) ∧ (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7) % 4 = 0 := by
  rw [Lat, Fin.sum_univ_eight]
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, sub_self, Int.zero_emod, true_and,
    IsEmpty.forall_iff, and_true]
  rfl

theorem lat_zero : Lat 0 := by rw [lat_iff]; simp

theorem Lat.add {u v : Pt} (hu : Lat u) (hv : Lat v) : Lat (u + v) := by
  rw [lat_iff] at hu hv ⊢
  simp only [Pi.add_apply]
  omega

theorem Lat.neg {u : Pt} (hu : Lat u) : Lat (-u) := by
  rw [lat_iff] at hu ⊢
  simp only [Pi.neg_apply]
  omega

theorem Lat.sub {u v : Pt} (hu : Lat u) (hv : Lat v) : Lat (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- The scalar product of doubled coordinates, four times that of the vectors. -/
def dot (u v : Pt) : ℤ := ∑ j, u j * v j

/-- The sum of the squares of the doubled coordinates. -/
def nsq (u : Pt) : ℤ := dot u u

theorem dot_comm (u v : Pt) : dot u v = dot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add (u v w : Pt) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem add_dot (u v w : Pt) : dot (u + v) w = dot u w + dot v w := by
  rw [dot_comm, dot_add, dot_comm w, dot_comm w]

theorem nsq_add (u v : Pt) : nsq (u + v) = nsq u + 2 * dot u v + nsq v := by
  rw [nsq, nsq, nsq, dot_add, add_dot, add_dot, dot_comm v u]; ring

theorem nsq_two (w : Pt) : nsq (w + w) = 4 * nsq w := by
  rw [nsq_add, nsq]; ring

theorem nsq_nonneg (u : Pt) : 0 ≤ nsq u :=
  Finset.sum_nonneg (s := Finset.univ) (f := fun j => u j * u j) fun _ _ => mul_self_nonneg _

theorem nsq_eq_zero {u : Pt} (h : nsq u = 0) : u = 0 := by
  funext j
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun j => u j * u j) fun _ _ => mul_self_nonneg _).1 h j (Finset.mem_univ j))

/-- Squared lengths in the lattice are even. -/
theorem Lat.dvd {u : Pt} (hu : Lat u) : (8 : ℤ) ∣ nsq u := by
  have h1 : ∀ x y : ℤ, (x - y) % 2 = 0 → ∃ k, x = y % 2 + 2 * k := fun x y h =>
    ⟨x / 2, by omega⟩
  rw [lat_iff] at hu
  obtain ⟨⟨h, h2, h3, h4, h5, h6, h7⟩, hs⟩ := hu
  obtain ⟨k0, e0⟩ := h1 (u 0) (u 0) (by simp)
  obtain ⟨k1, e1⟩ := h1 _ _ h
  obtain ⟨k2, e2⟩ := h1 _ _ h2
  obtain ⟨k3, e3⟩ := h1 _ _ h3
  obtain ⟨k4, e4⟩ := h1 _ _ h4
  obtain ⟨k5, e5⟩ := h1 _ _ h5
  obtain ⟨k6, e6⟩ := h1 _ _ h6
  obtain ⟨k7, e7⟩ := h1 _ _ h7
  have hsq : ∀ k : ℤ, ∃ m, k * k = k + 2 * m := fun k => by
    obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k)
    exact ⟨m, by linarith [mul_sub k k 1]⟩
  obtain ⟨m0, f0⟩ := hsq k0
  obtain ⟨m1, f1⟩ := hsq k1
  obtain ⟨m2, f2⟩ := hsq k2
  obtain ⟨m3, f3⟩ := hsq k3
  obtain ⟨m4, f4⟩ := hsq k4
  obtain ⟨m5, f5⟩ := hsq k5
  obtain ⟨m6, f6⟩ := hsq k6
  obtain ⟨m7, f7⟩ := hsq k7
  rw [nsq, dot, Fin.sum_univ_eight]
  have h01 : u 0 % 2 = 0 ∨ u 0 % 2 = 1 := by omega
  rcases h01 with h01 | h01
  · rw [h01] at e0 e1 e2 e3 e4 e5 e6 e7
    have hq : ∀ k : ℤ, (0 + 2 * k) * (0 + 2 * k) = 4 * (k * k) := fun k => by ring
    rw [e0, e1, e2, e3, e4, e5, e6, e7, hq, hq, hq, hq, hq, hq, hq, hq]
    omega
  · rw [h01] at e0 e1 e2 e3 e4 e5 e6 e7
    have hq : ∀ k : ℤ, (1 + 2 * k) * (1 + 2 * k) = 4 * (k * k) + 4 * k + 1 := fun k => by ring
    rw [e0, e1, e2, e3, e4, e5, e6, e7, hq, hq, hq, hq, hq, hq, hq, hq]
    omega

/-- The class of a lattice vector modulo twice the lattice, given by the parities of its scalar
products with the vectors of a basis. -/
def cl (u : Pt) : Fin 8 → Bool :=
  ![decide ((u 1 - u 2) % 4 = 0), decide ((u 2 - u 3) % 4 = 0), decide ((u 3 - u 4) % 4 = 0),
    decide ((u 4 - u 5) % 4 = 0), decide ((u 5 - u 6) % 4 = 0), decide ((u 6 - u 7) % 4 = 0),
    decide ((u 6 + u 7) % 4 = 0),
    decide ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7) % 8 = 0)]

/-- Congruence modulo twice the lattice. -/
def Cong (u v : Pt) : Prop := ∃ w, Lat w ∧ u = v + (w + w)

theorem Cong.symm {u v : Pt} (h : Cong u v) : Cong v u := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨-w, hw.neg, by abel⟩

theorem Cong.trans {u v w : Pt} (h : Cong u v) (h' : Cong v w) : Cong u w := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  exact ⟨b + a, hb.add ha, by abel⟩

theorem cong_of_cl {u v : Pt} (hu : Lat u) (hv : Lat v) (h : cl u = cl v) : Cong u v := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp only [cl, Matrix.cons_val, decide_eq_decide] at h0 h1 h2 h3 h4 h5 h6 h7
  obtain ⟨hd, hs⟩ := (lat_iff _).1 (hu.sub hv)
  rw [lat_iff] at hu hv
  simp only [Pi.sub_apply] at hd hs
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, a8⟩ := hu
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, b8⟩ := hv
  have hdiff : ∀ a b c d x y : ℤ, (a - x) % 2 = 0 → (b - x) % 2 = 0 → (c - y) % 2 = 0 →
      (d - y) % 2 = 0 → ((a - b) % 4 = 0 ↔ (c - d) % 4 = 0) → ((a - c) - (b - d)) % 4 = 0 := by
    intros; omega
  have hadd : ∀ a b c d x y : ℤ, (a - x) % 2 = 0 → (b - x) % 2 = 0 → (c - y) % 2 = 0 →
      (d - y) % 2 = 0 → ((a + b) % 4 = 0 ↔ (c + d) % 4 = 0) → ((a - c) + (b - d)) % 4 = 0 := by
    intros; omega
  have hsum : ∀ a b : ℤ, a % 4 = 0 → b % 4 = 0 → (a % 8 = 0 ↔ b % 8 = 0) → (a - b) % 8 = 0 := by
    intros; omega
  have e0 := hdiff _ _ _ _ _ _ a1 a2 b1 b2 h0
  have e1 := hdiff _ _ _ _ _ _ a2 a3 b2 b3 h1
  have e2 := hdiff _ _ _ _ _ _ a3 a4 b3 b4 h2
  have e3 := hdiff _ _ _ _ _ _ a4 a5 b4 b5 h3
  have e4 := hdiff _ _ _ _ _ _ a5 a6 b5 b6 h4
  have e5 := hdiff _ _ _ _ _ _ a6 a7 b6 b7 h5
  have e6 := hadd _ _ _ _ _ _ a6 a7 b6 b7 h6
  have e7 : ((u 0 - v 0) + (u 1 - v 1) + (u 2 - v 2) + (u 3 - v 3) + (u 4 - v 4) + (u 5 - v 5) +
      (u 6 - v 6) + (u 7 - v 7)) % 8 = 0 := by
    rw [← hsum _ _ a8 b8 h7]; congr 1; ring
  clear h h0 h1 h2 h3 h4 h5 h6 h7 hdiff hadd hsum a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8
  have key : ∀ j, ∃ k, u j - v j = k + k := by
    have h7 : (u 7 - v 7) % 2 = 0 := by clear e0 e1 e2 e3 e4 e7 hd hs; omega
    have h0 : (u 0 - v 0) % 2 = 0 := by clear e0 e1 e2 e3 e4 e5 e6 e7 hs; omega
    intro j
    refine ⟨(u j - v j) / 2, ?_⟩
    have : (u j - v j) % 2 = 0 := by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        clear e0 e1 e2 e3 e4 e5 e6 e7 hs <;> omega
    omega
  choose w hw using key
  refine ⟨w, ?_, funext fun j => by simp only [Pi.add_apply]; linarith [hw j]⟩
  simp only [hw] at e0 e1 e2 e3 e4 e5 e6 e7
  rw [lat_iff]
  clear hd hs hw
  omega

/-- Vectors congruent to one of squared length four have squared length at least four. -/
theorem sixteen_le {f g : Pt} (hf : Lat f) (h16 : nsq f = 16) (h : Cong g f) : 16 ≤ nsq g := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨a, ha⟩ := hw.dvd
  obtain ⟨b, hb⟩ := (hf.add hw).dvd
  rw [nsq_add] at hb
  have h1 : nsq (f + (w + w)) = nsq f + 4 * dot f w + 4 * nsq w := by
    rw [nsq_add, dot_add, nsq_two]; ring
  have h2 := nsq_nonneg (f + (w + w))
  by_contra hlt
  have h3 : nsq (f + (w + w)) = 0 := by omega
  have h4 := nsq_eq_zero h3
  have h5 : f = -w + -w := by
    rw [eq_neg_of_add_eq_zero_left h4]; abel
  obtain ⟨c, hc⟩ := hw.neg.dvd
  rw [h5, nsq_two] at h16
  omega

/-- Two congruent vectors of squared length four are equal, opposite or orthogonal. -/
theorem orthogonal_of_cong {f g : Pt} (hf : Lat f) (h16 : nsq f = 16) (hg : nsq g = 16)
    (h : Cong g f) : g = f ∨ g = -f ∨ dot g f = 0 := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨a, ha⟩ := hw.dvd
  obtain ⟨b, hb⟩ := (hf.add hw).dvd
  have hb' := hb
  rw [nsq_add] at hb'
  have h1 : nsq (f + (w + w)) = nsq f + 4 * dot f w + 4 * nsq w := by
    rw [nsq_add, dot_add, nsq_two]; ring
  have h2 := nsq_nonneg w
  have h3 := nsq_nonneg (f + w)
  have h4 : dot (f + (w + w)) f = nsq f + 2 * dot f w := by
    rw [add_dot, add_dot, dot_comm w f, nsq]; ring
  rcases eq_or_ne (nsq w) 0 with h5 | h5
  · left; rw [nsq_eq_zero h5]; simp
  · rcases eq_or_ne (nsq (f + w)) 0 with h6 | h6
    · right; left
      have := eq_neg_of_add_eq_zero_left (nsq_eq_zero h6)
      rw [this]; abel
    · right; right; omega

/-! ### The table -/

/-- A digit of an entry of the table, shifted to be symmetric about zero. -/
def digit (t n : ℕ) : ℤ := (t / 9 ^ n % 9 : ℕ) - 4

/-- The `k`-th vector encoded by an entry of the table. -/
def vec (t : ℕ) (k : Fin 8) : Pt := fun j => digit t (8 * k + j)

/-- The orthogonal frames. Each number encodes 64 digits to the base nine. -/
def table : List ℕ := [
  8195265417989562100219067727109245800675263369335465100259856,
  2955183505169192405332514057352963224520218382417292331594256,
  8192070732937722080024436882737004767752379310622857947071440,
  2951988820117352385137883212980720330805793453678744815551440,
  8220822898404282230743354407977650081070320341134467500807120,
  2980740985583912535856800738221348896999866653956891103597520,
  8479592375580597062872085983531690294284095909399464092515280,
  3239510462760227367985532313775238386098831750120718304099280,
  6150667080993766087366951019196243066775808643559201809251280,
  5568435757347058343490667278110685613607119015960980587363280,
  8191715767931962077780589011140088890672998762985129979301776,
  2951633855111592382894035341383804453726412906041016847781776,
  8220467933398522228499506536380734203990939793496739533037456,
  2980386020578152533612952866624433019920486106319163135827856,
  8479237410574837060628238111934774417204715361761736124745616,
  3239155497754467365741684442178322509019451202482990336329616,
  6150312115988006085123103147599327189696428095921473841481616,
  5568080792341298341246819406513769736527738468323252619593616,
  8223662618450362245246052928074137378012503482415529371158416,
  2983580705629992550359499258317836193942049795237952973948816,
  8482432095626677077374784503628177591226279050680525962866576,
  3242350182806307382488230833871725683041014891401780174450576,
  6153506801039846101869649539292730363717991784840263679602576,
  5571275477393138357993365798207172910549302157242042457714576,
  8511184259757378725389088012023054201126164061356357906853776,
  3271102346937009030502534342266602292940899902077612118437776,
  6182258965170547749883953047687606973617876795516095623589776,
  5600027641523840006007669306602049520449187167917874401701776,
  5923489487994233197050049162761295446446589960462446274070416,
  5858797118700154558841573191528210323505663530707674950780816,
  8191676327375766521975717025407098237664178168466691546563920,
  2951594414555396827089163355650813800717592311522578415043920,
  8220428492842326672694634550647743550982119198978301100299600,
  2980346580021956977808080880891442366911665511800724703090000,
  8479197970018641504823366126201783764195894767243297692007760,
  3239116057198271809936812456445331856010630607964551903591760,
  6150272675431810529318231161866336536687607501403035408743760,
  5568041351785102785441947420780779083518917873804814186855760,
  8223623177894166689441180942341146725003682887897090938420560,
  2983541265073796994554627272584845540933229200719514541210960,
  8482392655070481521569912517895186938217458456162087530128720,
  3242310742250111826683358848138735030032194296883341741712720,
  6153467360483650546064777553559739710709171190321825246864720,
  5571236036836942802188493812474182257540481562723604024976720,
  8511144819201183169584216026290063548117343466837919474115920,
  3271062906380813474697662356533611639932079307559173685699920,
  6182219524614352194079081061954616320609056200997657190851920,
  5599988200967644450202797320869058867440366573399435968963920,
  5923450047438037641245177177028304793437769365944007841332560,
  5858757678143959003036701205795219670496842936189236518042960,
  8223978142899926691301908319195969299894962939193182993562960,
  2983896230079556996415354649439668115824509252015606596353360,
  8482747620076241523430639894750009513108738507458179585271120,
  3242665707255871828544086224993557604923474348179433796855120,
  6153822325489410547925504930414562285600451241617917302007120,
  5571591001842702804049221189329004832431761614019696080119120,
  8511499784206943171444943403144886123008623518134011529258320,
  3271417871386573476558389733388434214823359358855265740842320,
  6182574489620112195939808438809438895500336252293749245994320,
  5600343165973404452063524697723881442331646624695528024106320,
  5923805012443797643105904553883127368329049417240099896474960,
  5859112643149719004897428582650042245388122987485328573185360,
  8514694469110354465668754904077650190775234180955142625639760,
  3274612556289984770782201234321198282589970021676396837223760,
  6185769174523523490163619939742202963266946915114880342375760,
  5603537850876815746287336198656645510098257287516659120487760,
  5926999697347208937329716054815891436095660080061230992856400,
  5862307328053130299121240083582806313154733650306459669566800,
  5898247533216507320348171178712967933076239164214062321911120,
  5891059492183831916102784959685713069049508645330785431799120,
  11135174336945340684328028547741601634186289584638686546703520,
  1801278821552854246932721359397014953688088441286337802739488,
  4130204224344226455165040903887928815376504994214254233467136,
  4388973701520541287293772479441818304471968682644533333857248,
  7300130319754080006675191184862822985188336413085432965265288,
  4417725865651242904275317355544725060366743677659821350922176,
  7328882483884781623656736060965729741083111408100720982330216,
  7070113006708466791528004485411689527865834432102176290510408,
  4741187603917094583295684940919419149081098291059869536915496,
  4420920550554654195051044483899629289807349310067348779445408,
  7332077168788192914432463189320633970523717040508248410853448,
  7073307691611878082303731613766593757306440064509703719033640,
  4744382288820505874071412069274323378521703923467396965438728,
  7044555527481176434289427384462931709352973874940102037364488,
  4715630124689804226057107839970661330568237733897795283769576,
  4456860635490762869586843624625935292339348321431890756834248,
  7368017388979981271944127566816050940392352461216044836421488,
  4421275515543922116248347498161285108546134283665191320754816,
  7332432133777460835629766203582289789262502014106090952162856,
  7073662656601146003501034628028249576045225038107546260343048,
  4744737253809773795268715083535979197260488897065239506748136,
  7044910492470444355486730398724587528091758848537944578673896,
  4715985089679072147254410854232317149307022707495637825078984,
  4457215600480030790784146638887591111078133295029733298143656,
  7368372353969249193141430581077706759131137434813887377730896,
  7041715807567033061262918817690845439749832846336599835083208,
  4712790404775660853030599273198575060965096705294293081488296,
  4454020915576619496560335057853849022736207292828388554552968,
  7365177669065837898917619000043964670789211432612542634140208,
  4425268750110059345841416811704418271364685083423009263135336,
  7336425503599277748198700753894533919417689223207163342722576,
  7077656014400236112433608847921928471031500605266062773158128,
  4748730611608861390547723300558215470280534472645323658255056,
  4421314956098285218603603388634802421739332080395149611247968,
  7332471574331823937985022094055807102455699810836049242656008,
  7073702097155509105856290518501766889238422834837504550836200,
  4744776694364136897623970974009496510453686693795197797241288,
  7044949933024807457841986289198104841284956645267902869167048,
  4716024530233435249609666744705834462500220504225596115572136,
  4457255041034393893139402529361108424271331091759691588636808,
  7368411794523612295496686471551224072324335231543845668224048,
  7041755248121396163618174708164362752943030643066558125576360,
  4712829845330023955385855163672092374158294502024251371981448,
  4454060356130982598915590948327366335929405089558346845046120,
  7365217109620201001272874890517481983982409229342500924633360,
  4425308190664422448196672702177935584557882880152967553628488,
  7336464944153640850553956644368051232610887019937121633215728,
  7077695454954599214788864738395445784224698401996021063651280,
  4748770052163224492902979191031732783473732269375281948748208,
  7041400283132128242037751199160613632016145173127079671639688,
  4712474880340756033805431654668343253231409032084772918044776,
  4453705391141714677335167439323617215002519619618868391109448,
  7364862144630933079692451381513732863055523759403022470696688,
  4424953225675154526616249193174186463630997410213489099691816,
  7336109979164372928973533135364302111684001549997643179279056,
  7077340489965331293208441229391696663297812932056542609714608,
  4748415087173956571322555682027983662546846799435803494811536,
  4421758540623314509869702721379805269034118381914485614361608,
  7332915294112532912226986663569920917087122521698639693948848,
  7074145804913491276461894757597315468700933903757539124384400,
  4745220402122116554576009210233602467949967771136800009481328,
  7045393639446931094710217879155914863324301678700653651211888,
  4716468236655556372824332331792201862573335546079914536308816,
  4457698747456514737059233937640678195819726790440074834553648,
  7368855500945733139416590871847015093089443103441498807312088]

/-- The conditions on an entry: eight lattice vectors of squared length four in a single class, no
two of them equal or opposite. -/
def Frame (t : ℕ) : Prop :=
  (∀ k, Lat (vec t k) ∧ cl (vec t k) = cl (vec t 0) ∧
    vec t k 0 * vec t k 0 + vec t k 1 * vec t k 1 + vec t k 2 * vec t k 2 +
      vec t k 3 * vec t k 3 + vec t k 4 * vec t k 4 + vec t k 5 * vec t k 5 +
      vec t k 6 * vec t k 6 + vec t k 7 * vec t k 7 = 16) ∧
    ∀ k l, k < l → vec t k ≠ vec t l ∧ vec t k ≠ -vec t l

instance : DecidablePred Frame := fun t => by unfold Frame; infer_instance

theorem table_length : table.length = 135 := by decide +kernel

theorem table_frame_0 : ∀ t ∈ (table.drop 0).take 27, Frame t := by decide +kernel

theorem table_frame_1 : ∀ t ∈ (table.drop 27).take 27, Frame t := by decide +kernel

theorem table_frame_2 : ∀ t ∈ (table.drop 54).take 27, Frame t := by decide +kernel

theorem table_frame_3 : ∀ t ∈ (table.drop 81).take 27, Frame t := by decide +kernel

theorem table_frame_4 : ∀ t ∈ (table.drop 108).take 27, Frame t := by decide +kernel

theorem table_frame : ∀ t ∈ table, Frame t := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  rw [table_length] at hi
  have key : ∀ a, a ≤ i → i < a + 27 → table[i] ∈ (table.drop a).take 27 := by
    intro a h1 h2
    rw [List.mem_take_iff_getElem]
    refine ⟨i - a, ?_, ?_⟩
    · rw [List.length_drop, table_length]; omega
    · rw [List.getElem_drop]; congr 1; omega
  by_cases h1 : i < 27
  · exact table_frame_0 _ (key 0 (by omega) (by omega))
  by_cases h2 : i < 54
  · exact table_frame_1 _ (key 27 (by omega) (by omega))
  by_cases h3 : i < 81
  · exact table_frame_2 _ (key 54 (by omega) (by omega))
  by_cases h4 : i < 108
  · exact table_frame_3 _ (key 81 (by omega) (by omega))
  · exact table_frame_4 _ (key 108 (by omega) (by omega))

theorem table_nodup : (table.map fun t => cl (vec t 0)).Nodup := by decide +kernel

theorem table_ne_zero : ∀ t ∈ table, cl (vec t 0) ≠ cl 0 := by decide +kernel

/-- The `k`-th vector of the frame of class `c`. -/
def fr (c : Fin 135) (k : Fin 8) : Pt := vec (table[c]'(by rw [table_length]; exact c.2)) k

theorem fr_frame (c : Fin 135) : Frame (table[c]'(by rw [table_length]; exact c.2)) :=
  table_frame _ (List.getElem_mem _)

theorem fr_lat (c : Fin 135) (k : Fin 8) : Lat (fr c k) := ((fr_frame c).1 k).1

theorem fr_nsq (c : Fin 135) (k : Fin 8) : nsq (fr c k) = 16 := by
  rw [nsq, dot, Fin.sum_univ_eight]
  exact ((fr_frame c).1 k).2.2

theorem fr_cong (c : Fin 135) (k l : Fin 8) : Cong (fr c k) (fr c l) :=
  cong_of_cl (fr_lat c k) (fr_lat c l)
    (((fr_frame c).1 k).2.1.trans ((fr_frame c).1 l).2.1.symm)

/-- The eight vectors of a frame are pairwise orthogonal. -/
theorem fr_orthogonal (c : Fin 135) {k l : Fin 8} (h : k ≠ l) : dot (fr c k) (fr c l) = 0 := by
  have key : ∀ k l, k < l → dot (fr c k) (fr c l) = 0 := fun k l hkl => by
    obtain ⟨h1, h2⟩ := (fr_frame c).2 k l hkl
    rcases orthogonal_of_cong (fr_lat c l) (fr_nsq c l) (fr_nsq c k) (fr_cong c k l) with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  rcases lt_or_gt_of_ne h with h | h
  · exact key k l h
  · rw [dot_comm]; exact key l k h

theorem cl_fr_injective : Function.Injective fun c => cl (fr c 0) := by
  intro c d h
  have h1 := List.nodup_iff_injective_getElem.1 table_nodup
  have h2 := @h1 ⟨c, by rw [List.length_map, table_length]; exact c.2⟩
    ⟨d, by rw [List.length_map, table_length]; exact d.2⟩ (by simpa [fr] using h)
  exact Fin.ext (Fin.mk.inj_iff.1 h2)

theorem cl_fr_ne_zero (c : Fin 135) : cl (fr c 0) ≠ cl 0 :=
  table_ne_zero _ (List.getElem_mem _)

end Eight

end ErdosRogersStarNumber
