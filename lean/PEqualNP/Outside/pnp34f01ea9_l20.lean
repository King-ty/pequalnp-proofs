import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l19

/-! # L20: first non-s10310 generic-shape instance closure (certificate route)

Random fit-shaped instance (seed 101, all 12 gates nonzero, det(Fwv) = 614031054387103184449926/65392365667504101395 ≠ 0).
Python exact-fraction solve (dl/_l20_instance.json): certK = Fwv⁻¹ verified.
E = standard basis; hmem via word-provenance (l15-l17 membership at generic
pair — here the instance supplies AmatG/BmatG equal to its own matrices, so
membership is by construction).  0-sorry. -/

namespace OG.LayeredL20

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL12

def ANFI : Fin 3 → Fin 3 → ℚ := ![![1, 3, -2], ![1, -1, 0], ![-3, 2, 1]]
def BNFI : Fin 3 → Fin 3 → ℚ := ![![-2, 1, -2], ![-1, 0, 2], ![3, -2, -1]]
def uI : Fin 3 → ℚ := ![(3), (-3), (0)]
def vI : Fin 3 → ℚ := ![(-1), (-2), (-3)]
def a0I : Fin 3 → ℚ := ![(3), (4), (1)]
def b0I : Fin 3 → ℚ := ![(-1), (3), (1)]
def a1I : Fin 3 → ℚ := ![(-1), (2), (2)]
def b1I : Fin 3 → ℚ := ![(-1), (-3), (2)]
def upI : Fin 3 → ℚ := ![(3), (0), (-1)]
def vpI : Fin 3 → ℚ := ![(-3), (1), (0)]
def c0I : Fin 3 → ℚ := ![(2), (2), (-1)]
def d0I : Fin 3 → ℚ := ![(2), (-3), (2)]
def c1I : Fin 3 → ℚ := ![(2), (-4), (3)]
def d1I : Fin 3 → ℚ := ![(-1), (4), (-3)]
def xI : Fin 3 → ℚ := ![(1), (-4), (1)]
def yI : Fin 3 → ℚ := ![(1), (-4), (0)]
def FwvI : Fin 9 → (Fin 3 → Fin 3 → ℚ) := ![![![78, 13, -143], ![-30, -5, 55], ![60, 10, -110]],
  ![![372, 62, -682], ![102, 17, -187], ![-24, -4, 44]],
  ![![-1078, -1323, 147], ![-946, -1161, 129], ![-484, -594, 66]],
  ![![4994, -2112, -3784], ![-4086, 1728, 3096], ![8853, -3744, -6708]],
  ![![30855, -7381, -29282], ![-29835, 7137, 28314], ![9945, -2379, -9438]],
  ![![-836, -2128, 1140], ![-594, -1512, 810], ![-627, -1596, 855]],
  ![![2975, 1225, -9625], ![-765, -315, 2475], ![969, 399, -3135]],
  ![![-1078, 2744, -2646], ![-110, 280, -270], ![-143, 364, -351]],
  ![![3349, 12411, -19109], ![-1513, -5607, 8633], ![221, 819, -1261]]]
def certKI : Fin 9 → Fin 9 → ℚ := ![![1539575360959509682577/74428006592376143569688, 765072222567372103/379734727512123181478, -4806311845843928591/10632572370339449081384, -3594332657931828413/37214003296188071784844, 622215408064339861/37214003296188071784844, 84808736565065117287/204677018129034394816642, -324631112887374882697/716369563451620381858247, 453153520223342154323/2865478253806481527432988, -2293092063370577423/409354036258068789633284],
  ![1297639863617545229653/74428006592376143569688, 351660717543859917/379734727512123181478, -4893524224946015843/10632572370339449081384, -7310600355027149087/111642009888564215354532, 1083784665986079131/111642009888564215354532, 130679206037907547297/307015527193551592224963, -948013173459560337583/2149108690354861145574741, 1427696415120086366009/2865478253806481527432988, 3936792463647034045/409354036258068789633284],
  ![253746649951706647371/18607001648094035892422, 39951523855528535/189867363756061590739, -765436869001728031/2658143092584862270346, -1633550962095706084/27910502472141053838633, 188143674390656116/27910502472141053838633, 166666102921866379285/614031054387103184449926, -1360983313014086819353/4298217380709722291149482, 225036849867154849451/1432739126903240763716494, -1825029550055601119/204677018129034394816642],
  ![-2932066802585005722551/446568039554256861418128, -2056754762739963199/2278408365072739088868, -30385494244458541567/63795434222036694488304, 4256272502810222627/223284019777128430709064, -6232982524820936231/223284019777128430709064, 192958936029202136177/1228062108774206368899852, 2775493765713663673411/8596434761419444582298964, -4392519002777270858105/17192869522838889164597928, -2908291269000025273/2456124217548412737799704],
  ![-1402489133822733183581/223284019777128430709064, -353563479472779263/379734727512123181478, -19271051507399847965/31897717111018347244152, -2999032941559668197/334926029665692646063596, 5244019691443596689/334926029665692646063596, 255291044599946572381/921046581580654776674889, 1563488267304459399581/6447326071064583436724223, 3167810914905201997643/8596434761419444582298964, -126819957469753863089/1228062108774206368899852],
  ![-372983516812339638433/37214003296188071784844, -1298591942320144420/569602091268184772217, -5051306373638292671/15948858555509173622076, 1524031415918921449/167463014832846323031798, 135406868644307843/167463014832846323031798, 148807496873954082025/1842093163161309553349778, 4251098332728549283151/12894652142129166873448446, -473138685730061008604/2149108690354861145574741, 6183533018293158503/307015527193551592224963],
  ![-8505355406632161650399/223284019777128430709064, -1623890572328564011/1139204182536369544434, 33313372124538677609/31897717111018347244152, 32607094163691507839/111642009888564215354532, -3377983181295154535/111642009888564215354532, -792805486444092511771/614031054387103184449926, 2183185979759377948657/4298217380709722291149482, -8436485694648234381401/8596434761419444582298964, 166430896457530042643/1228062108774206368899852],
  ![-11349674354592587870597/446568039554256861418128, -1368379934540417931/759469455024246362956, 75622924368118595107/63795434222036694488304, 51052596576986264971/669852059331385292127192, -8231053713107247175/669852059331385292127192, -5344923678759859601419/3684186326322619106699556, 11422004029604339066221/25789304284258333746896892, -17175330602555122095163/17192869522838889164597928, 235907704357922042449/2456124217548412737799704],
  ![-1343947713575338598821/37214003296188071784844, -300846421740512423/569602091268184772217, 10778982590559864521/15948858555509173622076, 27774930915562962263/167463014832846323031798, -1017386805944583041/167463014832846323031798, -792055923667410059795/921046581580654776674889, 2715893336063380369217/6447326071064583436724223, -3079414128860106685511/4298217380709722291149482, 65392365667504101395/614031054387103184449926]]

/-- Ek as a function: indicator of row-major position k (literal table). -/
def EkI : Fin 9 → (Fin 3 → Fin 3 → ℚ) := fun k =>
  ![![if k = 0 then (1:ℚ) else 0, if k = 1 then (1:ℚ) else 0, if k = 2 then (1:ℚ) else 0],
    ![if k = 3 then (1:ℚ) else 0, if k = 4 then (1:ℚ) else 0, if k = 5 then (1:ℚ) else 0],
    ![if k = 6 then (1:ℚ) else 0, if k = 7 then (1:ℚ) else 0, if k = 8 then (1:ℚ) else 0]]

def fin3I (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by omega⟩

set_option maxHeartbeats 4000000 in
theorem EkI_apply (k : Fin 9) (a b : Fin 3) :
    EkI k a b = if (k : ℕ) = 3 * a.val + b.val then (1 : ℚ) else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> norm_num [EkI]

/-- The nine standard basis matrices span the whole 3x3 space. -/
theorem span_range_EkI_top : Submodule.span ℚ (Set.range EkI) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro M
  have hM : M = ∑ i : Fin 3, ∑ j : Fin 3, M i j • EkI (fin3I i j) := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat,
      EkI_apply]
    fin_cases a <;> fin_cases b <;> simp [fin3I, Fin.val_mk] <;> norm_num [EkI]
  rw [hM]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.2 ⟨fin3I i j, rfl⟩))

def word9I : Fin 9 → List L :=
  ![[(none, false)], [(some 0, false)], [(some 1, false)], [(none, false), (some 2, false)], [(none, false), (some 2, true)], [(none, false), (some 1, false)], [(none, false), (some 1, true)], [(none, false), (some 0, false)], [(none, false), (some 0, true)]]
set_option maxHeartbeats 4000000 in
theorem FwvI_bind_0 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word9I 0) = FwvI 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word9I, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]
set_option maxHeartbeats 4000000 in
theorem FwvI_bind_1 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word9I 1) = FwvI 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word9I, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]
set_option maxHeartbeats 4000000 in
theorem FwvI_bind_2 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word9I 2) = FwvI 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word9I, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]
set_option maxHeartbeats 4000000 in
theorem FwvI_bind_3 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word9I 3) = FwvI 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word9I, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]
set_option maxHeartbeats 4000000 in
theorem FwvI_bind_4 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word9I 4) = FwvI 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word9I, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]
set_option maxHeartbeats 4000000 in
theorem FwvI_bind_5 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word9I 5) = FwvI 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word9I, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]
set_option maxHeartbeats 4000000 in
theorem FwvI_bind_6 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word9I 6) = FwvI 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word9I, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]
set_option maxHeartbeats 4000000 in
theorem FwvI_bind_7 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word9I 7) = FwvI 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word9I, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
theorem FwvI_bind_8 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word9I 8) = FwvI 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word9I, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
/-- Certificate identity: EkI k = ∑ j, certKI k j • FwvI j (exact). -/
theorem EkI_eq_sum (k : Fin 9) : EkI k = ∑ j : Fin 9, certKI k j • FwvI j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [EkI, FwvI, certKI, Fin.reduceFinMk] <;> ring_nf <;> norm_num

set_option maxHeartbeats 4000000 in
theorem word9I_bind (k : Fin 9) : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word9I k) = FwvI k := by
  fin_cases k
  · exact FwvI_bind_0
  · exact FwvI_bind_1
  · exact FwvI_bind_2
  · exact FwvI_bind_3
  · exact FwvI_bind_4
  · exact FwvI_bind_5
  · exact FwvI_bind_6
  · exact FwvI_bind_7
  · exact FwvI_bind_8

/-- Generic membership dispatch: word9I k functional ∈ rejects9 (l15-l17). -/
theorem member_of_word9I (k : Fin 9) :
    c2F (AmatG ANFI uI vI a0I b0I a1I b1I) (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI
        (word9I k)
      ∈ rejects9 (AmatG ANFI uI vI a0I b0I a1I b1I)
          (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL15.F0_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL15.F1_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI

theorem EkI_mem_span (k : Fin 9) :
    EkI k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFI uI vI a0I b0I a1I b1I)
        (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkI_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9I_bind j]
      exact OG.LayeredL20.member_of_word9I j))

set_option maxHeartbeats 4000000 in
/-- span-TOP for rejects9 at the seed-101 instance (certificate route). -/
theorem rejects9_span_top_S101 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFI uI vI a0I b0I a1I b1I)
        (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFI BNFI uI vI a0I b0I a1I b1I xI
    upI vpI c0I d0I c1I d1I yI EkI span_range_EkI_top EkI_mem_span

set_option maxHeartbeats 4000000 in
/-- hsub for rejects9 at the instance: every element is a word functional. -/
theorem rejects9_hsub_S101 (r : Fin 3 → Fin 3 → ℚ)
    (hr : r ∈ rejects9 (AmatG ANFI uI vI a0I b0I a1I b1I)
        (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI) :
    ∃ w : List L, ¬ Acc w 2 ∧
      r = c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
        (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI w :=
  OG.SpanTop.rejects9_hsub _ _ _ _ r hr

/-- **Generic-branch closure at the seed-101 instance**: the score bridge H
    (colour 2) with the rejects9 span-TOP is contradictory — first generic-shape
    (non-s10310) instance closed end-to-end via the certificate route. -/
theorem generic_branch_S101
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFI uI vI a0I b0I a1I b1I) xI w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFI upI vpI c0I d0I c1I d1I) yI w.reverse j)) ≠ 0 ↔ Acc w 2) : False := by
  have huA : AmatG ANFI uI vI a0I b0I a1I b1I (none, true)
      = AmatG ANFI uI vI a0I b0I a1I b1I (none, false) + OG.I1.outerM uI vI := rfl
  have huB : BmatG BNFI upI vpI c0I d0I c1I d1I (none, true)
      = BmatG BNFI upI vpI c0I d0I c1I d1I (none, false) + OG.I1.outerM upI vpI := by
    funext i j
    simp only [BmatG, Pi.add_apply, OG.I1.outerM]
  exact OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFI uI vI a0I b0I a1I b1I) (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI
    P Q H uI vI upI vpI huA huB
    (by simp [Fin.sum_univ_three, vI, xI]; norm_num)
    (by simp [Fin.sum_univ_three, vpI, yI]; norm_num)
    (rejects9 (AmatG ANFI uI vI a0I b0I a1I b1I)
      (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := rejects9_hsub_S101 r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S101

end OG.LayeredL20
