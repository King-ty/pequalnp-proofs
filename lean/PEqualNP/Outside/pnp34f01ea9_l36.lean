import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l32

/-! # L36: Y-class instance (draw 480 of seed-777 replay; historically labeled t=798) (dA=0, b0x=-2, FULL model h0=-2 h1=1 g0=2 g1=2)

Pool rank 6 < 9; closure via l32: F_[NT] ∈ span(rejects9) with the exact
coefficient table (Python exact solve, dl/_l36_draw480_data.json).  0-sorry. -/

namespace OG.LayeredL36

open OG.Run OG.Words OG.I1 OG.SpanTop

def ANFT : Fin 3 → Fin 3 → ℚ := ![![2, 1, -1], ![-3, -2, 2], ![0, -3, 3]]
def BNFT : Fin 3 → Fin 3 → ℚ := ![![3, -2, -2], ![-1, -3, 1], ![-1, 2, 0]]
def h0T : ℚ := (-2)
def h1T : ℚ := (1)
def g0T : ℚ := (2)
def g1T : ℚ := (2)
def uT : Fin 3 → ℚ := ![(1), (0), (-2)]
def vT : Fin 3 → ℚ := ![(0), (-3), (-3)]
def a0T : Fin 3 → ℚ := ![(-3), (-3), (-3)]
def b0T : Fin 3 → ℚ := ![(2), (2), (2)]
def a1T : Fin 3 → ℚ := ![(-3), (-1), (3)]
def b1T : Fin 3 → ℚ := ![(0), (-2), (0)]
def upT : Fin 3 → ℚ := ![(-2), (0), (-2)]
def vpT : Fin 3 → ℚ := ![(-2), (1), (3)]
def c0T : Fin 3 → ℚ := ![(-3), (0), (2)]
def d0T : Fin 3 → ℚ := ![(0), (-2), (2)]
def c1T : Fin 3 → ℚ := ![(1), (0), (1)]
def d1T : Fin 3 → ℚ := ![(0), (3), (-2)]
def xT : Fin 3 → ℚ := ![(3), (-2), (-2)]
def yT : Fin 3 → ℚ := ![(3), (3), (0)]
def AmatT : L → Fin 3 → Fin 3 → ℚ := fun e =>
  match e with
  | (none, false) => ANFT
  | (none, true) => fun i j => ANFT i j + uT i * vT j
  | (some 2, false) => ANFT
  | (some 2, true) => fun i j => ANFT i j + uT i * vT j
  | (some 1, false) => fun i j => ANFT i j + a0T i * b0T j
  | (some 1, true) => fun i j => ANFT i j + a0T i * b0T j + uT i * (vT j + h0T * b0T j)
  | (some 0, false) => fun i j => ANFT i j + a0T i * b0T j + a1T i * b1T j
  | (some 0, true) => fun i j => ANFT i j + a0T i * b0T j + a1T i * b1T j + (uT i + h1T * a1T i) * (vT j + h0T * b0T j)
def BmatT : L → Fin 3 → Fin 3 → ℚ := fun e =>
  match e with
  | (none, false) => BNFT
  | (none, true) => fun i j => BNFT i j + upT i * vpT j
  | (some 0, false) => BNFT
  | (some 0, true) => fun i j => BNFT i j + upT i * vpT j
  | (some 1, false) => fun i j => BNFT i j + c0T i * d0T j
  | (some 1, true) => fun i j => BNFT i j + c0T i * d0T j + upT i * (vpT j + g0T * d0T j)
  | (some 2, false) => fun i j => BNFT i j + c0T i * d0T j + c1T i * d1T j
  | (some 2, true) => fun i j => BNFT i j + c0T i * d0T j + c1T i * d1T j + upT i * (vpT j + g0T * d0T j + g1T * d1T j)
def FwvT : Fin 9 → (Fin 3 → Fin 3 → ℚ) := ![![![18, -72, 18], ![-27, 108, -27], ![0, 0, 0]],
  ![![0, 0, 0], ![-21, 84, -21], ![54, -216, 54]],
  ![![252, -144, -108], ![-63, 36, 27], ![126, -72, -54]],
  ![![342, 18, -162], ![0, 0, 0], ![3078, 162, -1458]],
  ![![3240, 180, -1440], ![0, 0, 0], ![-2916, -162, 1296]],
  ![![2205, 126, -945], ![1890, 108, -810], ![4725, 270, -2025]],
  ![![8100, 360, -4500], ![2430, 108, -1350], ![-4455, -198, 2475]],
  ![![-891, -1188, 891], ![0, 0, 0], ![2673, 3564, -2673]],
  ![![-3663, -3996, 3663], ![-1287, -1404, 1287], ![4554, 4968, -4554]]]
def coefT : Fin 9 → ℚ := ![-790977995443/65681705607, 423000753962/21893901869, -9593479431/3127700267, -45681408421/197045116821, 5200793711/9383100801, -7387739507/28149302403, 10471555597/65681705607, 39983251136/34404702937, 20000425/302680671]

def word9T : Fin 9 → List L :=
  ![ [(none, false)], [(some 0, false)], [(some 1, false)],
     [(none, false), (some 2, false)], [(none, false), (some 2, true)],
     [(none, false), (some 1, false)], [(none, false), (some 1, true)],
     [(none, false), (some 0, false)], [(none, false), (some 0, true)] ]

set_option maxHeartbeats 8000000 in
theorem FwvT_bind (k : Fin 9) : c2F AmatT BmatT xT yT (word9T k) = FwvT k := by
  fin_cases k
  all_goals
    simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
    funext i j
    simp only [word9T, AmatT, BmatT, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T,
      upT, vpT, c0T, d0T, c1T, d1T, xT, yT, h0T, h1T, g0T, g1T, Fin.sum_univ_three,
      OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
      List.reverse_cons, List.reverse_nil, List.nil_append,
      Option.some.injEq, reduceCtorEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_succ, Matrix.cons_val_two]
    fin_cases i <;> fin_cases j <;> norm_num [FwvT]

/-- hsub at this instance: every rejects9 element is a c2F of a reject word. -/
theorem rejects9_hsub_T (r : Fin 3 → Fin 3 → ℚ)
    (hr : r ∈ rejects9 AmatT BmatT xT yT) :
    ∃ w : List L, ¬ Acc w 2 ∧ r = c2F AmatT BmatT xT yT w :=
  rejects9_hsub AmatT BmatT xT yT r hr

/-- **The l32 hspan instance**: F_[NT] ∈ span(rejects9) at this instance. -/
theorem FNT_mem_span_T :
    OG.I1.outerM (mv (AmatT (none, true)) xT) (mv (BmatT (none, true)) yT)
      ∈ Submodule.span ℚ (↑(rejects9 AmatT BmatT xT yT) :
        Set (Fin 3 → Fin 3 → ℚ)) := by
  have hcoef : OG.I1.outerM (mv (AmatT (none, true)) xT) (mv (BmatT (none, true)) yT)
      = ∑ k : Fin 9, coefT k • FwvT k := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat,
      AmatT, BmatT, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T, upT, vpT, c0T, d0T,
      c1T, d1T, xT, yT, h0T, h1T, g0T, g1T, OG.I1.outerM, mv, runm,
      Matrix.head_cons, Matrix.tail_cons, List.reverse_cons, List.reverse_nil,
      List.nil_append, Option.some.injEq, reduceCtorEq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_zero, Fin.val_succ, Matrix.cons_val_two,
      Finset.sum_apply, Pi.add_apply]
    fin_cases a <;> fin_cases b <;>
      norm_num [FwvT, coefT, Fin.reduceFinMk] <;> ring_nf <;> norm_num
  rw [hcoef]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← FwvT_bind k]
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
              (Finset.mem_insert_self _ _))))))))))

end OG.LayeredL36
