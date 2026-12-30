import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l37

/-! # L38: t=1870 Y-class instance (dA=0, FULL model h0=-1 h1=1 g0=0 g1=1)

Pool rank 6 < 9; closure via l32 with the exact coefficient table
(dl/_l38_t1870_data.json).  0-sorry. -/

namespace OG.LayeredL38

open OG.Run OG.Words OG.I1 OG.SpanTop

def ANFU : Fin 3 → Fin 3 → ℚ := ![![0, -2, 3], ![0, 0, 0], ![-2, 2, -1]]
def BNFU : Fin 3 → Fin 3 → ℚ := ![![1, -2, -3], ![3, 0, 0], ![1, 0, -2]]
def h0U : ℚ := (-1)
def h1U : ℚ := (1)
def g0U : ℚ := (0)
def g1U : ℚ := (1)
def uU : Fin 3 → ℚ := ![(3), (0), (2)]
def vU : Fin 3 → ℚ := ![(-2), (-3), (3)]
def a0U : Fin 3 → ℚ := ![(3), (0), (-3)]
def b0U : Fin 3 → ℚ := ![(1), (-2), (-2)]
def a1U : Fin 3 → ℚ := ![(2), (0), (3)]
def b1U : Fin 3 → ℚ := ![(3), (-2), (3)]
def upU : Fin 3 → ℚ := ![(1), (3), (0)]
def vpU : Fin 3 → ℚ := ![(0), (3), (0)]
def c0U : Fin 3 → ℚ := ![(1), (2), (-3)]
def d0U : Fin 3 → ℚ := ![(-1), (-3), (2)]
def c1U : Fin 3 → ℚ := ![(-3), (-3), (-2)]
def d1U : Fin 3 → ℚ := ![(-3), (-3), (2)]
def xU : Fin 3 → ℚ := ![(1), (-2), (2)]
def yU : Fin 3 → ℚ := ![(-1), (-3), (3)]
def AmatU : L → Fin 3 → Fin 3 → ℚ := fun e =>
  match e with
  | (none, false) => ANFU
  | (none, true) => fun i j => ANFU i j + uU i * vU j
  | (some 2, false) => ANFU
  | (some 2, true) => fun i j => ANFU i j + uU i * vU j
  | (some 1, false) => fun i j => ANFU i j + a0U i * b0U j
  | (some 1, true) => fun i j => ANFU i j + a0U i * b0U j + uU i * (vU j + h0U * b0U j)
  | (some 0, false) => fun i j => ANFU i j + a0U i * b0U j + a1U i * b1U j
  | (some 0, true) => fun i j => ANFU i j + a0U i * b0U j + a1U i * b1U j + (uU i + h1U * a1U i) * (vU j + h0U * b0U j)
def BmatU : L → Fin 3 → Fin 3 → ℚ := fun e =>
  match e with
  | (none, false) => BNFU
  | (none, true) => fun i j => BNFU i j + upU i * vpU j
  | (some 0, false) => BNFU
  | (some 0, true) => fun i j => BNFU i j + upU i * vpU j
  | (some 1, false) => fun i j => BNFU i j + c0U i * d0U j
  | (some 1, true) => fun i j => BNFU i j + c0U i * d0U j + upU i * (vpU j + g0U * d0U j)
  | (some 2, false) => fun i j => BNFU i j + c0U i * d0U j + c1U i * d1U j
  | (some 2, true) => fun i j => BNFU i j + c0U i * d0U j + c1U i * d1U j + upU i * (vpU j + g0U * d0U j + g1U * d1U j)
def FwvU : Fin 9 → (Fin 3 → Fin 3 → ℚ) := ![![![-40, -30, -70], ![0, 0, 0], ![32, 24, 56]],
  ![![-156, -117, -273], ![0, 0, 0], ![-112, -84, -196]],
  ![![156, 377, -715], ![0, 0, 0], ![-132, -319, 605]],
  ![![-6744, 3024, -3360], ![0, 0, 0], ![-3372, 1512, -1680]],
  ![![-36816, 15444, -23244], ![0, 0, 0], ![-23600, 9900, -14900]],
  ![![6426, 1944, 6588], ![0, 0, 0], ![-10710, -3240, -10980]],
  ![![-25584, -1404, -17628], ![0, 0, 0], ![-37720, -2070, -25990]],
  ![![1518, -792, 660], ![0, 0, 0], ![-1656, 864, -720]],
  ![![-19312, 11076, -284], ![0, 0, 0], ![-28696, 16458, -422]]]
def coefU : Fin 9 → ℚ := ![151322285055109/4079543319424, 7390017961945/2039771659712, -5009930721/6891120472, 1131693623/861390059, -1695304609/6891120472, 1743729749/7752510531, 0, 0, 0]

def word9U : Fin 9 → List L :=
  ![ [(none, false)], [(some 0, false)], [(some 1, false)],
     [(none, false), (some 2, false)], [(none, false), (some 2, true)],
     [(none, false), (some 1, false)], [(none, false), (some 1, true)],
     [(none, false), (some 0, false)], [(none, false), (some 0, true)] ]

set_option maxHeartbeats 8000000 in
theorem FwvU_bind (k : Fin 9) : c2F AmatU BmatU xU yU (word9U k) = FwvU k := by
  fin_cases k
  all_goals
    simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
    funext i j
    simp only [word9U, AmatU, BmatU, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U,
      upU, vpU, c0U, d0U, c1U, d1U, xU, yU, h0U, h1U, g0U, g1U, Fin.sum_univ_three,
      OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
      List.reverse_cons, List.reverse_nil, List.nil_append,
      Option.some.injEq, reduceCtorEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_succ, Matrix.cons_val_two,
      Finset.sum_apply, Pi.add_apply]
    fin_cases i <;> fin_cases j <;> norm_num [FwvU]

/-- F_[NT] ∈ span(rejects9) at t=1870 (l32 hspan instance). -/
theorem FNT_mem_span_U :
    OG.I1.outerM (mv (AmatU (none, true)) xU) (mv (BmatU (none, true)) yU)
      ∈ Submodule.span ℚ (↑(rejects9 AmatU BmatU xU yU) :
        Set (Fin 3 → Fin 3 → ℚ)) := by
  have hcoef : OG.I1.outerM (mv (AmatU (none, true)) xU) (mv (BmatU (none, true)) yU)
      = ∑ k : Fin 9, coefU k • FwvU k := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat,
      AmatU, BmatU, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U, upU, vpU, c0U, d0U,
      c1U, d1U, xU, yU, h0U, h1U, g0U, g1U, OG.I1.outerM, mv, runm,
      Matrix.head_cons, Matrix.tail_cons, List.reverse_cons, List.reverse_nil,
      List.nil_append, Option.some.injEq, reduceCtorEq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_zero, Fin.val_succ, Matrix.cons_val_two,
      Finset.sum_apply, Pi.add_apply]
    fin_cases a <;> fin_cases b <;>
      norm_num [FwvU, coefU, Fin.reduceFinMk] <;> ring_nf <;> norm_num
  rw [hcoef]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← FwvU_bind k]
      unfold rejects9
      fin_cases k
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_self _ _)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_self _ _))))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_self _ _))))))))
  ))

/-- **The t=1870 closure**: H + F_NT∈span(rejects9) ⟹ False. -/
theorem generic_branch_U
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm AmatU xU w i)
        * (∑ j, Q 2 k j * runm BmatU yU w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.LayeredL32.false_of_FNT_mem_span AmatU BmatU xU yU P Q H FNT_mem_span_U

end OG.LayeredL38
