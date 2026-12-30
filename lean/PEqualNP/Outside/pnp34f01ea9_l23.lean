import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l22

/-! # L23: seeds 202/303/404 span-TOP + generic-branch closures

Ek21_eq_sum certificates + member dispatch (l15-l17) + Ek_mem_span
+ span-TOP + generic_branch per instance.  0-sorry. -/

namespace OG.LayeredL23

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL12

/-- seed 202 -/
def ANFA : Fin 3 → Fin 3 → ℚ := ![![3, 0, 3], ![-2, -1, 3], ![-3, 1, -2]]
def BNFA : Fin 3 → Fin 3 → ℚ := ![![3, 0, 0], ![1, 3, 1], ![-1, -1, 0]]
def uA : Fin 3 → ℚ := ![(-2), (-1), (4)]
def vA : Fin 3 → ℚ := ![(1), (1), (-3)]
def a0A : Fin 3 → ℚ := ![(-1), (1), (-4)]
def b0A : Fin 3 → ℚ := ![(-3), (4), (2)]
def a1A : Fin 3 → ℚ := ![(1), (-3), (0)]
def b1A : Fin 3 → ℚ := ![(-2), (0), (3)]
def upA : Fin 3 → ℚ := ![(0), (-2), (4)]
def vpA : Fin 3 → ℚ := ![(-2), (4), (3)]
def c0A : Fin 3 → ℚ := ![(-2), (3), (-4)]
def d0A : Fin 3 → ℚ := ![(-4), (-2), (1)]
def c1A : Fin 3 → ℚ := ![(3), (3), (-2)]
def d1A : Fin 3 → ℚ := ![(-4), (3), (-3)]
def xA : Fin 3 → ℚ := ![(-1), (-2), (-4)]
def yA : Fin 3 → ℚ := ![(-4), (-3), (3)]
def FwvA : Fin 9 → (Fin 3 → Fin 3 → ℚ) := ![![![180, 150, -105], ![96, 80, -56], ![-108, -90, 63]],
  ![![144, 120, -84], ![-108, -90, 63], ![-732, -610, 427]],
  ![![124, -130, 186], ![1302, -1365, 1953], ![-3782, 3965, -5673]],
  ![![3672, -360, -162], ![-13260, 1300, 585], ![-3876, 380, 171]],
  ![![-16728, 820, 1558], ![-23460, 1150, 2185], ![36924, -1810, -3439]],
  ![![9114, -1960, 147], ![-17856, 3840, -288], ![19530, -4200, 315]],
  ![![-9486, 1530, 357], ![-27156, 4380, 1022], ![56730, -9150, -2135]],
  ![![-288, -280, 176], ![2700, 2625, -1650], ![3780, 3675, -2310]],
  ![![-3888, -4860, 3456], ![900, 1125, -800], ![10980, 13725, -9760]]]
def certKA : Fin 9 → Fin 9 → ℚ := ![![1374111009743636008601/68919151506802852696236, 6715314659025332910709/689191515068028526962360, 3368900359184838021/19144208751889681304510, -171945787283476230335/137838303013605705392472, 6840513684460636097/5743262625566904391353, 9051972877401727633/7657683500755872521804, -79229328782286282367/68919151506802852696236, -166204306455878666/5743262625566904391353, 7067589179924316703/22973050502267617565412],
  ![359540845279104879269/3828841750377936260902, 1916782558955827017793/38288417503779362609020, 6971141602140167538/9572104375944840652255, -42338842314632506425/7657683500755872521804, 21110963671600267829/3828841750377936260902, 9624780202639840267/1914420875188968130451, -9838971653949071277/1914420875188968130451, 1759792255236741127/19144208751889681304510, 15297437341186683359/9572104375944840652255],
  ![288022576757491968396/1914420875188968130451, 1752265671058451143011/19144208751889681304510, 11604361042825567182/9572104375944840652255, -18067870766957131658/1914420875188968130451, 35477035730934680335/3828841750377936260902, 16455679531095861143/1914420875188968130451, -16617244454981823473/1914420875188968130451, 882542869840074087/1914420875188968130451, 5566718395961776145/1914420875188968130451],
  ![1037500642978361683013/206757454520408558088708, 5298090306626552416519/2067574545204085580887080, 1282956824491858651/9572104375944840652255, -255885991956948914105/413514909040817116177416, 3212379364556807044/5743262625566904391353, 12624411813699984205/22973050502267617565412, -113161601700785977537/206757454520408558088708, 3394879507181637440/17229787876700713174059, -3480803524206658297/68919151506802852696236],
  ![1052071213861172286932/51689363630102139522177, 3463390183077758986538/258446818150510697610885, 6109921495334055876/9572104375944840652255, -129359303089465022995/51689363630102139522177, 5007280692111262004/1914420875188968130451, 71544031756608523979/28716313127834521956765, -647685759213829474151/258446818150510697610885, 225943283567738907167/172297878767007131740590, -51786692014793181997/172297878767007131740590],
  ![2466614562117766784198/51689363630102139522177, 5453885572513311385547/258446818150510697610885, 12689373648908786724/9572104375944840652255, -567115736996973348659/103378727260204279044354, 21522386009623591785/3828841750377936260902, 30844334874718577755/5743262625566904391353, -279934074995253666343/51689363630102139522177, 28828874521257523415/17229787876700713174059, -11268745746789523618/17229787876700713174059],
  ![3660127190164860261169/1033787272602042790443540, 3955536808663545956267/10337872726020427904435400, 3565131364534979431/95721043759448406522550, -694173508122845500813/2067574545204085580887080, 17802302492672270053/57432626255669043913530, 35643088898842049039/114865252511338087827060, -305440438017649033511/1033787272602042790443540, 361634920711159624/86148939383503565870295, -8099434816826261111/344595757534014263481180],
  ![4416218998574907260056/258446818150510697610885, 4307407923695793616174/1292234090752553488054425, 9719930564863896378/47860521879724203261275, -383352785667020448167/258446818150510697610885, 15278517902506269676/9572104375944840652255, 42426237731239970501/28716313127834521956765, -401097379371295780349/258446818150510697610885, 36391546468716823709/172297878767007131740590, -19492679785185162829/172297878767007131740590],
  ![6585674799323228643136/258446818150510697610885, 11332785241531080720019/1292234090752553488054425, 14420250421785799218/47860521879724203261275, -1267060037831131082587/516893636301021395221770, 48752556172997980191/19144208751889681304510, 68738805017762364521/28716313127834521956765, -637514464384427130929/258446818150510697610885, 39879276785156330209/86148939383503565870295, -13989820986090884744/86148939383503565870295]]

/-- seed 303 -/
def ANFB : Fin 3 → Fin 3 → ℚ := ![![0, -3, -1], ![1, 2, -2], ![-2, 2, 2]]
def BNFB : Fin 3 → Fin 3 → ℚ := ![![-3, 2, 0], ![-3, -3, -1], ![-2, -2, -1]]
def uB : Fin 3 → ℚ := ![(-1), (-4), (4)]
def vB : Fin 3 → ℚ := ![(-4), (0), (4)]
def a0B : Fin 3 → ℚ := ![(-4), (-3), (0)]
def b0B : Fin 3 → ℚ := ![(-1), (4), (-2)]
def a1B : Fin 3 → ℚ := ![(2), (-4), (3)]
def b1B : Fin 3 → ℚ := ![(4), (-2), (-2)]
def upB : Fin 3 → ℚ := ![(-3), (-3), (3)]
def vpB : Fin 3 → ℚ := ![(2), (-2), (-1)]
def c0B : Fin 3 → ℚ := ![(4), (3), (1)]
def d0B : Fin 3 → ℚ := ![(4), (2), (1)]
def c1B : Fin 3 → ℚ := ![(-4), (3), (3)]
def d1B : Fin 3 → ℚ := ![(2), (-4), (4)]
def xB : Fin 3 → ℚ := ![(0), (2), (2)]
def yB : Fin 3 → ℚ := ![(-3), (-1), (3)]
def FwvB : Fin 9 → (Fin 3 → Fin 3 → ℚ) := ![![![-56, -72, -40], ![0, 0, 0], ![56, 72, 40]],
  ![![-280, -360, -200], ![140, 180, 100], ![-112, -144, -80]],
  ![![888, 576, 144], ![444, 288, 72], ![-296, -192, -48]],
  ![![-1944, -1512, -944], ![-5832, -4536, -2832], ![7776, 6048, 3776]],
  ![![-15984, -6048, -3960], ![-62160, -23520, -15400], ![63936, 24192, 15840]],
  ![![1512, 4536, 3072], ![0, 0, 0], ![2016, 6048, 4096]],
  ![![-1680, -3360, -2600], ![-10752, -21504, -16640], ![12096, 24192, 18720]],
  ![![216, 3816, 2664], ![-576, -10176, -7104], ![336, 5936, 4144]],
  ![![3264, 21488, 13600], ![1536, 10112, 6400], ![-3456, -22752, -14400]]]
def certKB : Fin 9 → Fin 9 → ℚ := ![![1349972195292993317/19806018710272901960, -121289974232588139/4951504677568225490, -1846936518023899/495150467756822549, -197989593212401/282943124432470028, -150420878372283/1980601871027290196, -5671796617003359/7922407484109160784, 16334176972506633/39612037420545803920, -9449847090393/12923992633130768, 3819046212028683/19806018710272901960],
  ![-4029155051719135741/19806018710272901960, 643149099121156679/9903009355136450980, 12240130421649009/990300935513645098, 3955903996945013/1697658746594820168, 2213539216428079/11883611226163741176, 44770264337533201/23767222452327482352, -139193708068076117/118836112261637411760, 24863825374749/12923992633130768, -1446863936138783/2475752338784112745],
  ![1402985065408458489/4951504677568225490, -885921340137592239/9903009355136450980, -17119637296222869/990300935513645098, -1917670072964315/565886248864940056, -947200937297841/3961203742054580392, -9738690479174669/3961203742054580392, 7910734483710543/4951504677568225490, -8266180660317/3230998158282692, 16467099302645109/19806018710272901960],
  ![10976566980907165/495150467756822549, -129751822636050137/19806018710272901960, -579154507025287/495150467756822549, 518264107095043/1131772497729880112, -4132881734096391/39612037420545803920, -2399377540687909/7922407484109160784, 6575260431445147/39612037420545803920, -2057931225363/6461996316565384, 1437686971171071/9903009355136450980],
  ![61003999789888342/495150467756822549, -362617978001189509/19806018710272901960, -79078100793789/495150467756822549, -10849072569741817/3395317493189640336, 26516443077986579/118836112261637411760, -8478652099699969/23767222452327482352, 23540868696073877/118836112261637411760, 645923178549/6461996316565384, 365045825289877/9903009355136450980],
  ![-97811827103461977/495150467756822549, 326190858799550547/9903009355136450980, 590802188454024/495150467756822549, 2616140995738331/565886248864940056, -703187230736988/2475752338784112745, 3445127240903759/3961203742054580392, -3986222302173311/9903009355136450980, -218515028229/3230998158282692, -324837899609943/2475752338784112745],
  ![105067975423889202/2475752338784112745, -531404057888588697/39612037420545803920, -8785204390946843/3961203742054580392, 482967154679523/2263544995459760224, -8284863738062403/79224074841091607840, -7936628305074477/15844814968218321568, 22286952829985259/79224074841091607840, -6991651157397/12923992633130768, 8250166811526579/39612037420545803920],
  ![1402600949353944969/39612037420545803920, 33976222194254349/9903009355136450980, 3359865232046811/990300935513645098, -1027243674693581/565886248864940056, 5123909703686281/19806018710272901960, 5796255223514351/15844814968218321568, -33185549518529747/79224074841091607840, 25076653741007/25847985266261536, -22558912455621189/79224074841091607840],
  ![-3389058938919413439/39612037420545803920, 227877322962364839/39612037420545803920, -12927042674297739/3961203742054580392, 6326006298074331/2263544995459760224, -26098457970921579/79224074841091607840, -108363753622451/3961203742054580392, 16903626376035051/39612037420545803920, -28640599279641/25847985266261536, 21421268624190879/79224074841091607840]]

/-- seed 404 -/
def ANFC : Fin 3 → Fin 3 → ℚ := ![![-3, 0, -3], ![1, -3, 2], ![1, -3, -1]]
def BNFC : Fin 3 → Fin 3 → ℚ := ![![-2, 0, -3], ![-3, 2, 2], ![3, 0, -3]]
def uC : Fin 3 → ℚ := ![(4), (-4), (-2)]
def vC : Fin 3 → ℚ := ![(-2), (-1), (-2)]
def a0C : Fin 3 → ℚ := ![(4), (-2), (0)]
def b0C : Fin 3 → ℚ := ![(2), (0), (4)]
def a1C : Fin 3 → ℚ := ![(-4), (0), (1)]
def b1C : Fin 3 → ℚ := ![(4), (-1), (-3)]
def upC : Fin 3 → ℚ := ![(-4), (0), (-3)]
def vpC : Fin 3 → ℚ := ![(2), (3), (2)]
def c0C : Fin 3 → ℚ := ![(-2), (4), (2)]
def d0C : Fin 3 → ℚ := ![(-3), (4), (-1)]
def c1C : Fin 3 → ℚ := ![(0), (-4), (4)]
def d1C : Fin 3 → ℚ := ![(1), (1), (0)]
def xC : Fin 3 → ℚ := ![(-1), (2), (-1)]
def yC : Fin 3 → ℚ := ![(3), (-1), (2)]
def FwvC : Fin 9 → (Fin 3 → Fin 3 → ℚ) := ![![![-72, -42, 18], ![108, 63, -27], ![72, 42, -18]],
  ![![72, 42, -18], ![-36, -21, 9], ![108, 63, -27]],
  ![![-324, 1206, 486], ![54, -201, -81], ![-108, 402, 162]],
  ![![0, 0, 0], ![441, -5082, 2331], ![819, -9438, 4329]],
  ![![5040, -7200, 3240], ![-2100, 3000, -1350], ![2940, -4200, 1890]],
  ![![-2160, 11616, -6480], ![2025, -10890, 6075], ![1755, -9438, 5265]],
  ![![-1968, 2400, -1368], ![1476, -1800, 1026], ![3444, -4200, 2394]],
  ![![-3780, -7056, 11340], ![675, 1260, -2025], ![1350, 2520, -4050]],
  ![![-28944, -15120, 14256], ![1206, 630, -594], ![9648, 5040, -4752]]]
def certKC : Fin 9 → Fin 9 → ℚ := ![![1709751980616623/557896925487728700, 599472174603253/278948462743864350, 4864887748171/111579385097545740, 38601741735571/2231587701950914800, 85222421488411/1487725134633943200, 34078872701267/743862567316971600, -73961580589993/495908378211314400, 481217871964/27894846274386435, -472589114559/20662849092138100],
  ![-346535155903253/74386256731697160, -42346073148502/9298282091462145, 1022542544969/14877251346339432, -76765747552981/297545026926788640, 5645228050777/99181675642262880, 8404477179863/99181675642262880, 8205720706349/33060558547420960, 341164939153/3719312836584858, -319586198167/12397709455282860],
  ![1230513557709353/836845388231593050, -3831091725163459/836845388231593050, 38861543695403/83684538823159305, -1453703741991463/6694763105852744400, 1039780554169067/4463175403901829600, 477214554603649/2231587701950914800, -87792997272307/495908378211314400, 14485803960811/167369077646318610, 2844128929493/557896925487728700],
  ![5965737540729187/557896925487728700, 41262710889781/139474231371932175, 7511105035697/111579385097545740, 235530470240849/2231587701950914800, -8015405519857/371931283658485800, 28543275457933/743862567316971600, -8379470777271/41325698184276200, 57953349472/5578969254877287, -644797983109/30994273638207150],
  ![-16830717163529/9298282091462145, -167552468129048/9298282091462145, -495375632599/1859656418292429, -8007155750992/9298282091462145, 6894394986703/12397709455282860, 521100758172/1033142454606905, 18483095147/4132569818427620, 196840992409/1859656418292429, 47886006641/6198854727641430],
  ![13926682447492739/1673690776463186100, -9614001293914843/418422694115796525, -78484470542591/334738155292637220, -8704495015400747/6694763105852744400, 1220811388009471/1115793850975457400, 2629806245087201/2231587701950914800, -39082588134029/41325698184276200, 1839487981763/16736907764631861, 21560896082381/278948462743864350],
  ![137788193431487/557896925487728700, 650981167953341/139474231371932175, -7412928552731/111579385097545740, -3594166082351/2231587701950914800, 147641647544/46491410457310725, -19286151897427/743862567316971600, 1374012566581/10331424546069050, 122367077056/27894846274386435, 142945936051/30994273638207150],
  ![340323472459559/37193128365848580, 61429499991212/9298282091462145, 6417128782633/7438625673169716, 30067169253193/148772513463394320, 230034882391/6198854727641430, 161887215527/16530279273710480, -539869356287/1033142454606905, -313339296661/1859656418292429, 293090423521/6198854727641430],
  ![20431601296613089/1673690776463186100, 1970047291472077/418422694115796525, 569067365655443/334738155292637220, 2345458377246803/6694763105852744400, 81559462976197/557896925487728700, -44814997240169/2231587701950914800, -13002607311737/20662849092138100, -25452995119753/83684538823159305, 20022311056741/278948462743864350]]

/-- Ek: indicator of row-major position k (shared across instances). -/
def Ek21 : Fin 9 → (Fin 3 → Fin 3 → ℚ) := fun k =>
  ![![if k = 0 then (1:ℚ) else 0, if k = 1 then (1:ℚ) else 0, if k = 2 then (1:ℚ) else 0],
    ![if k = 3 then (1:ℚ) else 0, if k = 4 then (1:ℚ) else 0, if k = 5 then (1:ℚ) else 0],
    ![if k = 6 then (1:ℚ) else 0, if k = 7 then (1:ℚ) else 0, if k = 8 then (1:ℚ) else 0]]

def fin321 (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by omega⟩

set_option maxHeartbeats 4000000 in
theorem Ek21_apply (k : Fin 9) (a b : Fin 3) :
    Ek21 k a b = if (k : ℕ) = 3 * a.val + b.val then (1 : ℚ) else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> norm_num [Ek21]

/-- The nine standard basis matrices span the whole 3x3 space. -/
theorem span_range_Ek21_top : Submodule.span ℚ (Set.range Ek21) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro M
  have hM : M = ∑ i : Fin 3, ∑ j : Fin 3, M i j • Ek21 (fin321 i j) := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat,
      Ek21_apply]
    fin_cases a <;> fin_cases b <;> simp [fin321, Fin.val_mk] <;> norm_num [Ek21]
  rw [hM]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.2 ⟨fin321 i j, rfl⟩))


/-- word9 list (rejects9 order) — shared. -/
def word921 : Fin 9 → List L :=
  ![ [(none, false)], [(some 0, false)], [(some 1, false)],
     [(none, false), (some 2, false)], [(none, false), (some 2, true)],
     [(none, false), (some 1, false)], [(none, false), (some 1, true)],
     [(none, false), (some 0, false)], [(none, false), (some 0, true)] ]


set_option maxHeartbeats 4000000 in
theorem FwvA_bind_0 : c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 0) = FwvA 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFA, BNFA, uA, vA, a0A, b0A, a1A, b1A, upA, vpA, c0A, d0A, c1A, d1A, xA, yA, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvA]

set_option maxHeartbeats 4000000 in
theorem FwvA_bind_1 : c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 1) = FwvA 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFA, BNFA, uA, vA, a0A, b0A, a1A, b1A, upA, vpA, c0A, d0A, c1A, d1A, xA, yA, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvA]

set_option maxHeartbeats 4000000 in
theorem FwvA_bind_2 : c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 2) = FwvA 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFA, BNFA, uA, vA, a0A, b0A, a1A, b1A, upA, vpA, c0A, d0A, c1A, d1A, xA, yA, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvA]

set_option maxHeartbeats 4000000 in
theorem FwvA_bind_3 : c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 3) = FwvA 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFA, BNFA, uA, vA, a0A, b0A, a1A, b1A, upA, vpA, c0A, d0A, c1A, d1A, xA, yA, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvA]

set_option maxHeartbeats 4000000 in
theorem FwvA_bind_4 : c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 4) = FwvA 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFA, BNFA, uA, vA, a0A, b0A, a1A, b1A, upA, vpA, c0A, d0A, c1A, d1A, xA, yA, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvA]

set_option maxHeartbeats 4000000 in
theorem FwvA_bind_5 : c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 5) = FwvA 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFA, BNFA, uA, vA, a0A, b0A, a1A, b1A, upA, vpA, c0A, d0A, c1A, d1A, xA, yA, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvA]

set_option maxHeartbeats 4000000 in
theorem FwvA_bind_6 : c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 6) = FwvA 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFA, BNFA, uA, vA, a0A, b0A, a1A, b1A, upA, vpA, c0A, d0A, c1A, d1A, xA, yA, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvA]

set_option maxHeartbeats 4000000 in
theorem FwvA_bind_7 : c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 7) = FwvA 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFA, BNFA, uA, vA, a0A, b0A, a1A, b1A, upA, vpA, c0A, d0A, c1A, d1A, xA, yA, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvA]

set_option maxHeartbeats 4000000 in
theorem FwvA_bind_8 : c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 8) = FwvA 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFA, BNFA, uA, vA, a0A, b0A, a1A, b1A, upA, vpA, c0A, d0A, c1A, d1A, xA, yA, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvA]

set_option maxHeartbeats 4000000 in
theorem word9A_bind (k : Fin 9) : c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 k) = FwvA k := by
  fin_cases k
  · exact FwvA_bind_0
  · exact FwvA_bind_1
  · exact FwvA_bind_2
  · exact FwvA_bind_3
  · exact FwvA_bind_4
  · exact FwvA_bind_5
  · exact FwvA_bind_6
  · exact FwvA_bind_7
  · exact FwvA_bind_8


set_option maxHeartbeats 4000000 in
theorem FwvB_bind_0 : c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 0) = FwvB 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFB, BNFB, uB, vB, a0B, b0B, a1B, b1B, upB, vpB, c0B, d0B, c1B, d1B, xB, yB, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvB]

set_option maxHeartbeats 4000000 in
theorem FwvB_bind_1 : c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 1) = FwvB 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFB, BNFB, uB, vB, a0B, b0B, a1B, b1B, upB, vpB, c0B, d0B, c1B, d1B, xB, yB, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvB]

set_option maxHeartbeats 4000000 in
theorem FwvB_bind_2 : c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 2) = FwvB 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFB, BNFB, uB, vB, a0B, b0B, a1B, b1B, upB, vpB, c0B, d0B, c1B, d1B, xB, yB, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvB]

set_option maxHeartbeats 4000000 in
theorem FwvB_bind_3 : c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 3) = FwvB 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFB, BNFB, uB, vB, a0B, b0B, a1B, b1B, upB, vpB, c0B, d0B, c1B, d1B, xB, yB, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvB]

set_option maxHeartbeats 4000000 in
theorem FwvB_bind_4 : c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 4) = FwvB 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFB, BNFB, uB, vB, a0B, b0B, a1B, b1B, upB, vpB, c0B, d0B, c1B, d1B, xB, yB, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvB]

set_option maxHeartbeats 4000000 in
theorem FwvB_bind_5 : c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 5) = FwvB 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFB, BNFB, uB, vB, a0B, b0B, a1B, b1B, upB, vpB, c0B, d0B, c1B, d1B, xB, yB, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvB]

set_option maxHeartbeats 4000000 in
theorem FwvB_bind_6 : c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 6) = FwvB 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFB, BNFB, uB, vB, a0B, b0B, a1B, b1B, upB, vpB, c0B, d0B, c1B, d1B, xB, yB, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvB]

set_option maxHeartbeats 4000000 in
theorem FwvB_bind_7 : c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 7) = FwvB 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFB, BNFB, uB, vB, a0B, b0B, a1B, b1B, upB, vpB, c0B, d0B, c1B, d1B, xB, yB, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvB]

set_option maxHeartbeats 4000000 in
theorem FwvB_bind_8 : c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 8) = FwvB 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFB, BNFB, uB, vB, a0B, b0B, a1B, b1B, upB, vpB, c0B, d0B, c1B, d1B, xB, yB, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvB]

set_option maxHeartbeats 4000000 in
theorem word9B_bind (k : Fin 9) : c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 k) = FwvB k := by
  fin_cases k
  · exact FwvB_bind_0
  · exact FwvB_bind_1
  · exact FwvB_bind_2
  · exact FwvB_bind_3
  · exact FwvB_bind_4
  · exact FwvB_bind_5
  · exact FwvB_bind_6
  · exact FwvB_bind_7
  · exact FwvB_bind_8


set_option maxHeartbeats 4000000 in
theorem FwvC_bind_0 : c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 0) = FwvC 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFC, BNFC, uC, vC, a0C, b0C, a1C, b1C, upC, vpC, c0C, d0C, c1C, d1C, xC, yC, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvC]

set_option maxHeartbeats 4000000 in
theorem FwvC_bind_1 : c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 1) = FwvC 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFC, BNFC, uC, vC, a0C, b0C, a1C, b1C, upC, vpC, c0C, d0C, c1C, d1C, xC, yC, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvC]

set_option maxHeartbeats 4000000 in
theorem FwvC_bind_2 : c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 2) = FwvC 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFC, BNFC, uC, vC, a0C, b0C, a1C, b1C, upC, vpC, c0C, d0C, c1C, d1C, xC, yC, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvC]

set_option maxHeartbeats 4000000 in
theorem FwvC_bind_3 : c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 3) = FwvC 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFC, BNFC, uC, vC, a0C, b0C, a1C, b1C, upC, vpC, c0C, d0C, c1C, d1C, xC, yC, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvC]

set_option maxHeartbeats 4000000 in
theorem FwvC_bind_4 : c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 4) = FwvC 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFC, BNFC, uC, vC, a0C, b0C, a1C, b1C, upC, vpC, c0C, d0C, c1C, d1C, xC, yC, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvC]

set_option maxHeartbeats 4000000 in
theorem FwvC_bind_5 : c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 5) = FwvC 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFC, BNFC, uC, vC, a0C, b0C, a1C, b1C, upC, vpC, c0C, d0C, c1C, d1C, xC, yC, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvC]

set_option maxHeartbeats 4000000 in
theorem FwvC_bind_6 : c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 6) = FwvC 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFC, BNFC, uC, vC, a0C, b0C, a1C, b1C, upC, vpC, c0C, d0C, c1C, d1C, xC, yC, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvC]

set_option maxHeartbeats 4000000 in
theorem FwvC_bind_7 : c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 7) = FwvC 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFC, BNFC, uC, vC, a0C, b0C, a1C, b1C, upC, vpC, c0C, d0C, c1C, d1C, xC, yC, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvC]

set_option maxHeartbeats 4000000 in
theorem FwvC_bind_8 : c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 8) = FwvC 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word921, AmatG, BmatG, ANFC, BNFC, uC, vC, a0C, b0C, a1C, b1C, upC, vpC, c0C, d0C, c1C, d1C, xC, yC, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvC]

set_option maxHeartbeats 4000000 in
theorem word9C_bind (k : Fin 9) : c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 k) = FwvC k := by
  fin_cases k
  · exact FwvC_bind_0
  · exact FwvC_bind_1
  · exact FwvC_bind_2
  · exact FwvC_bind_3
  · exact FwvC_bind_4
  · exact FwvC_bind_5
  · exact FwvC_bind_6
  · exact FwvC_bind_7
  · exact FwvC_bind_8

set_option maxHeartbeats 4000000 in
theorem EkA_eq_sum (k : Fin 9) : Ek21 k = ∑ j : Fin 9, certKA k j • FwvA j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek21, FwvA, certKA, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_202 (k : Fin 9) :
    c2F (AmatG ANFA uA vA a0A b0A a1A b1A)
        (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA (word921 k)
      ∈ rejects9 (AmatG ANFA uA vA a0A b0A a1A b1A)
          (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFA BNFA uA vA a0A b0A a1A b1A xA upA vpA c0A d0A c1A d1A yA
  · exact OG.LayeredL15.F0_mem_rejects9 ANFA BNFA uA vA a0A b0A a1A b1A xA upA vpA c0A d0A c1A d1A yA
  · exact OG.LayeredL15.F1_mem_rejects9 ANFA BNFA uA vA a0A b0A a1A b1A xA upA vpA c0A d0A c1A d1A yA
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFA BNFA uA vA a0A b0A a1A b1A xA upA vpA c0A d0A c1A d1A yA
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFA BNFA uA vA a0A b0A a1A b1A xA upA vpA c0A d0A c1A d1A yA
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFA BNFA uA vA a0A b0A a1A b1A xA upA vpA c0A d0A c1A d1A yA
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFA BNFA uA vA a0A b0A a1A b1A xA upA vpA c0A d0A c1A d1A yA
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFA BNFA uA vA a0A b0A a1A b1A xA upA vpA c0A d0A c1A d1A yA
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFA BNFA uA vA a0A b0A a1A b1A xA upA vpA c0A d0A c1A d1A yA

theorem EkA_mem_span (k : Fin 9) :
    Ek21 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFA uA vA a0A b0A a1A b1A)
        (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkA_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9A_bind j]
      exact member_word9_202 j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S202 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFA uA vA a0A b0A a1A b1A)
        (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFA BNFA uA vA a0A b0A a1A b1A xA
    upA vpA c0A d0A c1A d1A yA Ek21 span_range_Ek21_top EkA_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S202
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFA uA vA a0A b0A a1A b1A) xA w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFA upA vpA c0A d0A c1A d1A) yA w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFA uA vA a0A b0A a1A b1A)
    (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA
    P Q H uA vA upA vpA rfl rfl
    (by simp [Fin.sum_univ_three, vA, xA] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpA, yA] <;> norm_num)
    (rejects9 (AmatG ANFA uA vA a0A b0A a1A b1A)
      (BmatG BNFA upA vpA c0A d0A c1A d1A) xA yA)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S202

set_option maxHeartbeats 4000000 in
theorem EkB_eq_sum (k : Fin 9) : Ek21 k = ∑ j : Fin 9, certKB k j • FwvB j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek21, FwvB, certKB, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_303 (k : Fin 9) :
    c2F (AmatG ANFB uB vB a0B b0B a1B b1B)
        (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB (word921 k)
      ∈ rejects9 (AmatG ANFB uB vB a0B b0B a1B b1B)
          (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFB BNFB uB vB a0B b0B a1B b1B xB upB vpB c0B d0B c1B d1B yB
  · exact OG.LayeredL15.F0_mem_rejects9 ANFB BNFB uB vB a0B b0B a1B b1B xB upB vpB c0B d0B c1B d1B yB
  · exact OG.LayeredL15.F1_mem_rejects9 ANFB BNFB uB vB a0B b0B a1B b1B xB upB vpB c0B d0B c1B d1B yB
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFB BNFB uB vB a0B b0B a1B b1B xB upB vpB c0B d0B c1B d1B yB
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFB BNFB uB vB a0B b0B a1B b1B xB upB vpB c0B d0B c1B d1B yB
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFB BNFB uB vB a0B b0B a1B b1B xB upB vpB c0B d0B c1B d1B yB
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFB BNFB uB vB a0B b0B a1B b1B xB upB vpB c0B d0B c1B d1B yB
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFB BNFB uB vB a0B b0B a1B b1B xB upB vpB c0B d0B c1B d1B yB
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFB BNFB uB vB a0B b0B a1B b1B xB upB vpB c0B d0B c1B d1B yB

theorem EkB_mem_span (k : Fin 9) :
    Ek21 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFB uB vB a0B b0B a1B b1B)
        (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkB_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9B_bind j]
      exact member_word9_303 j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S303 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFB uB vB a0B b0B a1B b1B)
        (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFB BNFB uB vB a0B b0B a1B b1B xB
    upB vpB c0B d0B c1B d1B yB Ek21 span_range_Ek21_top EkB_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S303
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFB uB vB a0B b0B a1B b1B) xB w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFB upB vpB c0B d0B c1B d1B) yB w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFB uB vB a0B b0B a1B b1B)
    (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB
    P Q H uB vB upB vpB rfl rfl
    (by simp [Fin.sum_univ_three, vB, xB] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpB, yB] <;> norm_num)
    (rejects9 (AmatG ANFB uB vB a0B b0B a1B b1B)
      (BmatG BNFB upB vpB c0B d0B c1B d1B) xB yB)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S303

set_option maxHeartbeats 4000000 in
theorem EkC_eq_sum (k : Fin 9) : Ek21 k = ∑ j : Fin 9, certKC k j • FwvC j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek21, FwvC, certKC, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_404 (k : Fin 9) :
    c2F (AmatG ANFC uC vC a0C b0C a1C b1C)
        (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC (word921 k)
      ∈ rejects9 (AmatG ANFC uC vC a0C b0C a1C b1C)
          (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFC BNFC uC vC a0C b0C a1C b1C xC upC vpC c0C d0C c1C d1C yC
  · exact OG.LayeredL15.F0_mem_rejects9 ANFC BNFC uC vC a0C b0C a1C b1C xC upC vpC c0C d0C c1C d1C yC
  · exact OG.LayeredL15.F1_mem_rejects9 ANFC BNFC uC vC a0C b0C a1C b1C xC upC vpC c0C d0C c1C d1C yC
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFC BNFC uC vC a0C b0C a1C b1C xC upC vpC c0C d0C c1C d1C yC
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFC BNFC uC vC a0C b0C a1C b1C xC upC vpC c0C d0C c1C d1C yC
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFC BNFC uC vC a0C b0C a1C b1C xC upC vpC c0C d0C c1C d1C yC
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFC BNFC uC vC a0C b0C a1C b1C xC upC vpC c0C d0C c1C d1C yC
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFC BNFC uC vC a0C b0C a1C b1C xC upC vpC c0C d0C c1C d1C yC
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFC BNFC uC vC a0C b0C a1C b1C xC upC vpC c0C d0C c1C d1C yC

theorem EkC_mem_span (k : Fin 9) :
    Ek21 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFC uC vC a0C b0C a1C b1C)
        (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkC_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9C_bind j]
      exact member_word9_404 j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S404 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFC uC vC a0C b0C a1C b1C)
        (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFC BNFC uC vC a0C b0C a1C b1C xC
    upC vpC c0C d0C c1C d1C yC Ek21 span_range_Ek21_top EkC_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S404
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFC uC vC a0C b0C a1C b1C) xC w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFC upC vpC c0C d0C c1C d1C) yC w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFC uC vC a0C b0C a1C b1C)
    (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC
    P Q H uC vC upC vpC rfl rfl
    (by simp [Fin.sum_univ_three, vC, xC] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpC, yC] <;> norm_num)
    (rejects9 (AmatG ANFC uC vC a0C b0C a1C b1C)
      (BmatG BNFC upC vpC c0C d0C c1C d1C) xC yC)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S404

end OG.LayeredL23
