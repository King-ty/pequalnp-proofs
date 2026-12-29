import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_class2_unified
import PEqualNP.Outside.pnp34f01ea9_rejects10

/-! # Class-ii instance at probe seed0: numeric 9-word LI gate closes the branch

Numeric facts (dl/_iter16_*.py, exact-Fraction real model, probe seed0 with
h1 = 0, b0.x = b1.x = 0, xi = -6, nu = -7):
  * the minimal rejects9 table COLLAPSES at class-ii: c2F[NF] = c2F[0F]
    (the a0-term is killed by b0.x = 0 on the A side; 0F adds nothing on the
    B side), so the 9 functionals span only 8 dims (rank hist over 200
    class-ii seeds: {8: 160, 7: 31, 6: 8, 5: 1});
  * the repair word [NT, NF] (a legal colour-2 reject) restores rank 9 on
    82/100 class-ii seeds; at seed0 the 9 functionals have det
    21590747260967990801203200 != 0.
So the instance feeds the generic branch through the 10-word carrier set
rejects10 (the same repair the all_parallel family needed): the nine
functionals below (8 rejects9 words + the rejects10 repair word [NT, 1F])
span TOP (exact coefK certificates, solved by exact 9x9 rational
elimination, det 157978443046201156907827200), each is the c2F of a
colour-2 rejected word in rejects10, and generic_branch_of_span_top closes
to False.  0-sorry. -/

namespace OG.Abside.InstanceS0

open OG.Run OG.Words OG.I1 OG.SpanTop

def xS0 : Fin 3 → ℚ := ![(4 : ℚ), (-2 : ℚ), (-2 : ℚ)]
def yS0 : Fin 3 → ℚ := ![(-1 : ℚ), (-1 : ℚ), (-3 : ℚ)]
def uS0 : Fin 3 → ℚ := ![(2 : ℚ), (2 : ℚ), (-3 : ℚ)]
def vS0 : Fin 3 → ℚ := ![(0 : ℚ), (0 : ℚ), (3 : ℚ)]
def upS0 : Fin 3 → ℚ := ![(2 : ℚ), (-1 : ℚ), (2 : ℚ)]
def vpS0 : Fin 3 → ℚ := ![(3 : ℚ), (1 : ℚ), (1 : ℚ)]
def a0S0 : Fin 3 → ℚ := ![(0 : ℚ), (1 : ℚ), (3 : ℚ)]
def b0S0 : Fin 3 → ℚ := ![(2 : ℚ), (3 : ℚ), (1 : ℚ)]
def a1S0 : Fin 3 → ℚ := ![(-3 : ℚ), (-3 : ℚ), (-3 : ℚ)]
def b1S0 : Fin 3 → ℚ := ![(-2 : ℚ), (-2 : ℚ), (-2 : ℚ)]
def c0S0 : Fin 3 → ℚ := ![(-3 : ℚ), (-2 : ℚ), (2 : ℚ)]
def d0S0 : Fin 3 → ℚ := ![(-1 : ℚ), (3 : ℚ), (-2 : ℚ)]
def c1S0 : Fin 3 → ℚ := ![(1 : ℚ), (3 : ℚ), (-2 : ℚ)]
def d1S0 : Fin 3 → ℚ := ![(0 : ℚ), (-3 : ℚ), (-1 : ℚ)]
def ANFS0 : Fin 3 → Fin 3 → ℚ := ![![(-2 : ℚ), (-2 : ℚ), (2 : ℚ)], ![(1 : ℚ), (1 : ℚ), (1 : ℚ)], ![(-2 : ℚ), (2 : ℚ), (-2 : ℚ)]]
def BNFS0 : Fin 3 → Fin 3 → ℚ := ![![(-1 : ℚ), (0 : ℚ), (-1 : ℚ)], ![(-1 : ℚ), (3 : ℚ), (2 : ℚ)], ![(2 : ℚ), (-2 : ℚ), (-2 : ℚ)]]
def h0S0 : ℚ := 0
def h1S0 : ℚ := 0
def g0S0 : ℚ := -1
def g1S0 : ℚ := 2

def AmatS0 : L → Fin 3 → Fin 3 → ℚ := fun e => match e with
  | (Option.none, false) => ANFS0
  | (Option.none, true) => fun i j => ANFS0 i j + uS0 i * vS0 j
  | (Option.some 2, false) => ANFS0
  | (Option.some 2, true) => fun i j => ANFS0 i j + uS0 i * vS0 j
  | (Option.some 1, false) => fun i j => ANFS0 i j + a0S0 i * b0S0 j
  | (Option.some 1, true) => fun i j => ANFS0 i j + a0S0 i * b0S0 j + uS0 i * (vS0 j + h0S0 * b0S0 j)
  | (Option.some 0, false) => fun i j => ANFS0 i j + a0S0 i * b0S0 j + a1S0 i * b1S0 j
  | (Option.some 0, true) => fun i j => ANFS0 i j + a0S0 i * b0S0 j + a1S0 i * b1S0 j + (uS0 i + h1S0 * a1S0 i) * (vS0 j + h0S0 * b0S0 j)

def BmatS0 : L → Fin 3 → Fin 3 → ℚ := fun e => match e with
  | (Option.none, false) => BNFS0
  | (Option.none, true) => fun i j => BNFS0 i j + upS0 i * vpS0 j
  | (Option.some 0, false) => BNFS0
  | (Option.some 0, true) => fun i j => BNFS0 i j + upS0 i * vpS0 j
  | (Option.some 1, false) => fun i j => BNFS0 i j + c0S0 i * d0S0 j
  | (Option.some 1, true) => fun i j => BNFS0 i j + c0S0 i * d0S0 j + upS0 i * (vpS0 j + g0S0 * d0S0 j)
  | (Option.some 2, false) => fun i j => BNFS0 i j + c0S0 i * d0S0 j + c1S0 i * d1S0 j
  | (Option.some 2, true) => fun i j => BNFS0 i j + c0S0 i * d0S0 j + c1S0 i * d1S0 j + upS0 i * (vpS0 j + g0S0 * d0S0 j + g1S0 * d1S0 j)
/-- The nine reject words at the instance (8 from rejects9 + the repair word [NT, NF]). -/
def word9 : Fin 9 → List L :=
  ![[(Option.some (0 : Fin 3), false)],
    [(Option.some (1 : Fin 3), false)],
    [(none, false), (Option.some (2 : Fin 3), false)],
    [(none, false), (Option.some (2 : Fin 3), true)],
    [(none, false), (Option.some (1 : Fin 3), false)],
    [(none, false), (Option.some (1 : Fin 3), true)],
    [(none, false), (Option.some (0 : Fin 3), false)],
    [(none, false), (Option.some (0 : Fin 3), true)],
    [(none, true), (Option.some (1 : Fin 3), false)]]

/-- The nine c2F functionals, transcribed as explicit rationals
    (row-major flattening of each 3x3 matrix; checked by Fwv_bind). -/
def Fwv : Fin 9 → Fin 3 → Fin 3 → ℚ :=
  ![![![(-32 : ℚ), (64 : ℚ), (-48 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(-32 : ℚ), (64 : ℚ), (-48 : ℚ)]],
    ![![(64 : ℚ), (128 : ℚ), (-112 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(64 : ℚ), (128 : ℚ), (-112 : ℚ)]],
    ![![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (-192 : ℚ), (192 : ℚ)], ![(0 : ℚ), (384 : ℚ), (-384 : ℚ)]],
    ![![(192 : ℚ), (-528 : ℚ), (480 : ℚ)], ![(256 : ℚ), (-704 : ℚ), (640 : ℚ)], ![(-416 : ℚ), (1144 : ℚ), (-1040 : ℚ)]],
    ![![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(240 : ℚ), (480 : ℚ), (480 : ℚ)], ![(240 : ℚ), (480 : ℚ), (480 : ℚ)]],
    ![![(-1824 : ℚ), (48 : ℚ), (1632 : ℚ)], ![(-3344 : ℚ), (88 : ℚ), (2992 : ℚ)], ![(1216 : ℚ), (-32 : ℚ), (-1088 : ℚ)]],
    ![![(960 : ℚ), (1536 : ℚ), (-1152 : ℚ)], ![(1360 : ℚ), (2176 : ℚ), (-1632 : ℚ)], ![(1360 : ℚ), (2176 : ℚ), (-1632 : ℚ)]],
    ![![(-2592 : ℚ), (1296 : ℚ), (288 : ℚ)], ![(-3312 : ℚ), (1656 : ℚ), (368 : ℚ)], ![(-1152 : ℚ), (576 : ℚ), (128 : ℚ)]],
    ![![(-4872 : ℚ), (1176 : ℚ), (-5376 : ℚ)], ![(5104 : ℚ), (-1232 : ℚ), (5632 : ℚ)], ![(11716 : ℚ), (-2828 : ℚ), (12928 : ℚ)]]]

set_option maxHeartbeats 4000000 in
theorem Fwv_bind_0 : c2F AmatS0 BmatS0 xS0 yS0 [(Option.some (0 : Fin 3), false)] = Fwv 0 := by
  have hA : runm AmatS0 xS0 [(Option.some (0 : Fin 3), false)] = mv (AmatS0 ((Option.some (0 : Fin 3)), false)) xS0 := rfl
  have hB : runm BmatS0 yS0 [(Option.some (0 : Fin 3), false)].reverse = mv (BmatS0 ((Option.some (0 : Fin 3)), false)) yS0 := rfl
  have hc : c2F AmatS0 BmatS0 xS0 yS0 [(Option.some (0 : Fin 3), false)]
      = OG.I1.outerM (mv (AmatS0 ((Option.some (0 : Fin 3)), false)) xS0) (mv (BmatS0 ((Option.some (0 : Fin 3)), false)) yS0) := by
    simp only [c2F, hA, hB]
  rw [hc]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OG.I1.outerM, mv, Fin.sum_univ_three, AmatS0, BmatS0, ANFS0, BNFS0, uS0, vS0, upS0, vpS0, a0S0, b0S0, a1S0, b1S0, c0S0, d0S0, c1S0, d1S0, h0S0, h1S0, g0S0, g1S0, xS0, yS0, Fwv] <;>
    norm_num

set_option maxHeartbeats 4000000 in
theorem Fwv_bind_1 : c2F AmatS0 BmatS0 xS0 yS0 [(Option.some (1 : Fin 3), false)] = Fwv 1 := by
  have hA : runm AmatS0 xS0 [(Option.some (1 : Fin 3), false)] = mv (AmatS0 ((Option.some (1 : Fin 3)), false)) xS0 := rfl
  have hB : runm BmatS0 yS0 [(Option.some (1 : Fin 3), false)].reverse = mv (BmatS0 ((Option.some (1 : Fin 3)), false)) yS0 := rfl
  have hc : c2F AmatS0 BmatS0 xS0 yS0 [(Option.some (1 : Fin 3), false)]
      = OG.I1.outerM (mv (AmatS0 ((Option.some (1 : Fin 3)), false)) xS0) (mv (BmatS0 ((Option.some (1 : Fin 3)), false)) yS0) := by
    simp only [c2F, hA, hB]
  rw [hc]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OG.I1.outerM, mv, Fin.sum_univ_three, AmatS0, BmatS0, ANFS0, BNFS0, uS0, vS0, upS0, vpS0, a0S0, b0S0, a1S0, b1S0, c0S0, d0S0, c1S0, d1S0, h0S0, h1S0, g0S0, g1S0, xS0, yS0, Fwv] <;>
    norm_num

set_option maxHeartbeats 4000000 in
theorem Fwv_bind_2 : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (2 : Fin 3), false)] = Fwv 2 := by
  have hA : runm AmatS0 xS0 [(Option.none, false), (Option.some (2 : Fin 3), false)]
      = mv (AmatS0 ((Option.some (2 : Fin 3)), false)) (mv (AmatS0 (Option.none, false)) xS0) := by rw [runm_two]
  have hB : runm BmatS0 yS0 [(Option.none, false), (Option.some (2 : Fin 3), false)].reverse
      = mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (2 : Fin 3)), false)) yS0) := by rw [runm_two_rev]
  have hc : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (2 : Fin 3), false)]
      = OG.I1.outerM (mv (AmatS0 ((Option.some (2 : Fin 3)), false)) (mv (AmatS0 (Option.none, false)) xS0))
          (mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (2 : Fin 3)), false)) yS0)) := by
    simp only [c2F, hA, hB]
  rw [hc]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OG.I1.outerM, mv, Fin.sum_univ_three, AmatS0, BmatS0, ANFS0, BNFS0, uS0, vS0, upS0, vpS0, a0S0, b0S0, a1S0, b1S0, c0S0, d0S0, c1S0, d1S0, h0S0, h1S0, g0S0, g1S0, xS0, yS0, Fwv] <;>
    norm_num

set_option maxHeartbeats 4000000 in
theorem Fwv_bind_3 : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (2 : Fin 3), true)] = Fwv 3 := by
  have hA : runm AmatS0 xS0 [(Option.none, false), (Option.some (2 : Fin 3), true)]
      = mv (AmatS0 ((Option.some (2 : Fin 3)), true)) (mv (AmatS0 (Option.none, false)) xS0) := by rw [runm_two]
  have hB : runm BmatS0 yS0 [(Option.none, false), (Option.some (2 : Fin 3), true)].reverse
      = mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (2 : Fin 3)), true)) yS0) := by rw [runm_two_rev]
  have hc : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (2 : Fin 3), true)]
      = OG.I1.outerM (mv (AmatS0 ((Option.some (2 : Fin 3)), true)) (mv (AmatS0 (Option.none, false)) xS0))
          (mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (2 : Fin 3)), true)) yS0)) := by
    simp only [c2F, hA, hB]
  rw [hc]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OG.I1.outerM, mv, Fin.sum_univ_three, AmatS0, BmatS0, ANFS0, BNFS0, uS0, vS0, upS0, vpS0, a0S0, b0S0, a1S0, b1S0, c0S0, d0S0, c1S0, d1S0, h0S0, h1S0, g0S0, g1S0, xS0, yS0, Fwv] <;>
    norm_num

set_option maxHeartbeats 4000000 in
theorem Fwv_bind_4 : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (1 : Fin 3), false)] = Fwv 4 := by
  have hA : runm AmatS0 xS0 [(Option.none, false), (Option.some (1 : Fin 3), false)]
      = mv (AmatS0 ((Option.some (1 : Fin 3)), false)) (mv (AmatS0 (Option.none, false)) xS0) := by rw [runm_two]
  have hB : runm BmatS0 yS0 [(Option.none, false), (Option.some (1 : Fin 3), false)].reverse
      = mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (1 : Fin 3)), false)) yS0) := by rw [runm_two_rev]
  have hc : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (1 : Fin 3), false)]
      = OG.I1.outerM (mv (AmatS0 ((Option.some (1 : Fin 3)), false)) (mv (AmatS0 (Option.none, false)) xS0))
          (mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (1 : Fin 3)), false)) yS0)) := by
    simp only [c2F, hA, hB]
  rw [hc]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OG.I1.outerM, mv, Fin.sum_univ_three, AmatS0, BmatS0, ANFS0, BNFS0, uS0, vS0, upS0, vpS0, a0S0, b0S0, a1S0, b1S0, c0S0, d0S0, c1S0, d1S0, h0S0, h1S0, g0S0, g1S0, xS0, yS0, Fwv] <;>
    norm_num

set_option maxHeartbeats 4000000 in
theorem Fwv_bind_5 : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (1 : Fin 3), true)] = Fwv 5 := by
  have hA : runm AmatS0 xS0 [(Option.none, false), (Option.some (1 : Fin 3), true)]
      = mv (AmatS0 ((Option.some (1 : Fin 3)), true)) (mv (AmatS0 (Option.none, false)) xS0) := by rw [runm_two]
  have hB : runm BmatS0 yS0 [(Option.none, false), (Option.some (1 : Fin 3), true)].reverse
      = mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (1 : Fin 3)), true)) yS0) := by rw [runm_two_rev]
  have hc : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (1 : Fin 3), true)]
      = OG.I1.outerM (mv (AmatS0 ((Option.some (1 : Fin 3)), true)) (mv (AmatS0 (Option.none, false)) xS0))
          (mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (1 : Fin 3)), true)) yS0)) := by
    simp only [c2F, hA, hB]
  rw [hc]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OG.I1.outerM, mv, Fin.sum_univ_three, AmatS0, BmatS0, ANFS0, BNFS0, uS0, vS0, upS0, vpS0, a0S0, b0S0, a1S0, b1S0, c0S0, d0S0, c1S0, d1S0, h0S0, h1S0, g0S0, g1S0, xS0, yS0, Fwv] <;>
    norm_num

set_option maxHeartbeats 4000000 in
theorem Fwv_bind_6 : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (0 : Fin 3), false)] = Fwv 6 := by
  have hA : runm AmatS0 xS0 [(Option.none, false), (Option.some (0 : Fin 3), false)]
      = mv (AmatS0 ((Option.some (0 : Fin 3)), false)) (mv (AmatS0 (Option.none, false)) xS0) := by rw [runm_two]
  have hB : runm BmatS0 yS0 [(Option.none, false), (Option.some (0 : Fin 3), false)].reverse
      = mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (0 : Fin 3)), false)) yS0) := by rw [runm_two_rev]
  have hc : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (0 : Fin 3), false)]
      = OG.I1.outerM (mv (AmatS0 ((Option.some (0 : Fin 3)), false)) (mv (AmatS0 (Option.none, false)) xS0))
          (mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (0 : Fin 3)), false)) yS0)) := by
    simp only [c2F, hA, hB]
  rw [hc]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OG.I1.outerM, mv, Fin.sum_univ_three, AmatS0, BmatS0, ANFS0, BNFS0, uS0, vS0, upS0, vpS0, a0S0, b0S0, a1S0, b1S0, c0S0, d0S0, c1S0, d1S0, h0S0, h1S0, g0S0, g1S0, xS0, yS0, Fwv] <;>
    norm_num

set_option maxHeartbeats 4000000 in
theorem Fwv_bind_7 : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (0 : Fin 3), true)] = Fwv 7 := by
  have hA : runm AmatS0 xS0 [(Option.none, false), (Option.some (0 : Fin 3), true)]
      = mv (AmatS0 ((Option.some (0 : Fin 3)), true)) (mv (AmatS0 (Option.none, false)) xS0) := by rw [runm_two]
  have hB : runm BmatS0 yS0 [(Option.none, false), (Option.some (0 : Fin 3), true)].reverse
      = mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (0 : Fin 3)), true)) yS0) := by rw [runm_two_rev]
  have hc : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, false), (Option.some (0 : Fin 3), true)]
      = OG.I1.outerM (mv (AmatS0 ((Option.some (0 : Fin 3)), true)) (mv (AmatS0 (Option.none, false)) xS0))
          (mv (BmatS0 (Option.none, false)) (mv (BmatS0 ((Option.some (0 : Fin 3)), true)) yS0)) := by
    simp only [c2F, hA, hB]
  rw [hc]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OG.I1.outerM, mv, Fin.sum_univ_three, AmatS0, BmatS0, ANFS0, BNFS0, uS0, vS0, upS0, vpS0, a0S0, b0S0, a1S0, b1S0, c0S0, d0S0, c1S0, d1S0, h0S0, h1S0, g0S0, g1S0, xS0, yS0, Fwv] <;>
    norm_num

set_option maxHeartbeats 4000000 in
theorem Fwv_bind_8 : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, true), (Option.some (1 : Fin 3), false)] = Fwv 8 := by
  have hA : runm AmatS0 xS0 [(Option.none, true), (Option.some (1 : Fin 3), false)]
      = mv (AmatS0 ((Option.some (1 : Fin 3)), false)) (mv (AmatS0 (Option.none, true)) xS0) := by rw [runm_two]
  have hB : runm BmatS0 yS0 [(Option.none, true), (Option.some (1 : Fin 3), false)].reverse
      = mv (BmatS0 (Option.none, true)) (mv (BmatS0 ((Option.some (1 : Fin 3)), false)) yS0) := by rw [runm_two_rev]
  have hc : c2F AmatS0 BmatS0 xS0 yS0 [(Option.none, true), (Option.some (1 : Fin 3), false)]
      = OG.I1.outerM (mv (AmatS0 ((Option.some (1 : Fin 3)), false)) (mv (AmatS0 (Option.none, true)) xS0))
          (mv (BmatS0 (Option.none, true)) (mv (BmatS0 ((Option.some (1 : Fin 3)), false)) yS0)) := by
    simp only [c2F, hA, hB]
  rw [hc]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OG.I1.outerM, mv, Fin.sum_univ_three, AmatS0, BmatS0, ANFS0, BNFS0, uS0, vS0, upS0, vpS0, a0S0, b0S0, a1S0, b1S0, c0S0, d0S0, c1S0, d1S0, h0S0, h1S0, g0S0, g1S0, xS0, yS0, Fwv] <;>
    norm_num

theorem word9_bind (k : Fin 9) : c2F AmatS0 BmatS0 xS0 yS0 (word9 k) = Fwv k := by
  fin_cases k
  · exact Fwv_bind_0
  · exact Fwv_bind_1
  · exact Fwv_bind_2
  · exact Fwv_bind_3
  · exact Fwv_bind_4
  · exact Fwv_bind_5
  · exact Fwv_bind_6
  · exact Fwv_bind_7
  · exact Fwv_bind_8

/-- Certificate coefficients: Ek k = ∑ j, coefK k j • Fwv j (exact rational solve). -/
def coefK : Fin 9 → Fin 9 → ℚ :=
  ![![(-594363213/91737679456 : ℚ), (3799899901/458688397280 : ℚ), (-12001835599/4128195575520 : ℚ), (28241281/57336049660 : ℚ), (9237487703/20640977877600 : ℚ), (-6124321/688032595920 : ℚ), (-16272685/91737679456 : ℚ), (-35987617/688032595920 : ℚ), (-2193483/57336049660 : ℚ)],
    ![(2673945185/126139309252 : ℚ), (24586808161/1261393092520 : ℚ), (-29920732889/1032048893880 : ℚ), (9098636973/1261393092520 : ℚ), (-635735812123/227050756653600 : ℚ), (9583843727/15136717110240 : ℚ), (1111068305/3027343422048 : ℚ), (58049353/458688397280 : ℚ), (319808759/1892089638780 : ℚ)],
    ![(9531559199/1009114474016 : ℚ), (89973148143/5045572370080 : ℚ), (-86518797443/2752130383680 : ℚ), (21873804167/2522786185040 : ℚ), (-526735048349/151367171102400 : ℚ), (2339353171/3784179277560 : ℚ), (3711082979/6054686844096 : ℚ), (252150799/688032595920 : ℚ), (32837194/157674136565 : ℚ)],
    ![(8713955691/504557237008 : ℚ), (-8002166487/2522786185040 : ℚ), (-22508721619/4128195575520 : ℚ), (4371252011/3784179277560 : ℚ), (-11828720243/56762689163400 : ℚ), (925832537/3784179277560 : ℚ), (105473563/504557237008 : ℚ), (-120126521/344016297960 : ℚ), (48795311/1892089638780 : ℚ)],
    ![(238965775/126139309252 : ℚ), (-7351347537/630696546260 : ℚ), (49835656339/4128195575520 : ℚ), (-1834460002/473022409695 : ℚ), (257218704841/113525378326800 : ℚ), (-279299639/7568358555120 : ℚ), (-80423069/1513671711024 : ℚ), (-76323931/229344198640 : ℚ), (-21758068/157674136565 : ℚ)],
    ![(502651717/45868839728 : ℚ), (-1293874881/229344198640 : ℚ), (18176964427/2752130383680 : ℚ), (-833298787/344016297960 : ℚ), (13752852983/6880325959200 : ℚ), (129182857/688032595920 : ℚ), (-86461009/275213038368 : ℚ), (-354216221/688032595920 : ℚ), (-4293553/43002037245 : ℚ)],
    ![(-25089237/2866802483 : ℚ), (43442049/14334012415 : ℚ), (-9418750247/4128195575520 : ℚ), (41466706/43002037245 : ℚ), (-20429208371/20640977877600 : ℚ), (6348419/86004074490 : ℚ), (23330477/91737679456 : ℚ), (52145327/344016297960 : ℚ), (13266983/172008148980 : ℚ)],
    ![(-5460404935/504557237008 : ℚ), (18114906771/2522786185040 : ℚ), (-19550876443/4128195575520 : ℚ), (4269277231/1892089638780 : ℚ), (-164472215639/227050756653600 : ℚ), (-1598515147/7568358555120 : ℚ), (402828079/3027343422048 : ℚ), (118965237/229344198640 : ℚ), (26379737/315348273130 : ℚ)],
    ![(-6347504083/1009114474016 : ℚ), (51402579999/5045572370080 : ℚ), (-27724327069/2752130383680 : ℚ), (22586502283/7568358555120 : ℚ), (-129845897507/151367171102400 : ℚ), (-374179807/3784179277560 : ℚ), (15431197/6054686844096 : ℚ), (294273497/688032595920 : ℚ), (48592166/473022409695 : ℚ)]]

/-- The nine standard basis matrices (row-major position k). -/
def Ek : Fin 9 → Fin 3 → Fin 3 → ℚ := ![![![(1 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)]],
    ![![(0 : ℚ), (1 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)]],
    ![![(0 : ℚ), (0 : ℚ), (1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)]],
    ![![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(1 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)]],
    ![![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)]],
    ![![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)]],
    ![![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(1 : ℚ), (0 : ℚ), (0 : ℚ)]],
    ![![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1 : ℚ), (0 : ℚ)]],
    ![![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (1 : ℚ)]]]

set_option maxHeartbeats 4000000 in
theorem certs_valid : forall (k : Fin 9) (i j : Fin 3),
    ((coefK k 0 * Fwv 0 i j) + (coefK k 1 * Fwv 1 i j) + (coefK k 2 * Fwv 2 i j) + (coefK k 3 * Fwv 3 i j) + (coefK k 4 * Fwv 4 i j) + (coefK k 5 * Fwv 5 i j) + (coefK k 6 * Fwv 6 i j) + (coefK k 7 * Fwv 7 i j) + (coefK k 8 * Fwv 8 i j)) = Ek k i j := by
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [Fwv, coefK, Ek]

/-- `Ek k` is the indicator matrix of the row-major position `k`. -/
def fin3 (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by omega⟩

set_option maxHeartbeats 4000000 in
theorem Ek_apply (k : Fin 9) (a b : Fin 3) :
    Ek k a b = if (k : ℕ) = 3 * a.val + b.val then (1 : ℚ) else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> norm_num [Ek]

set_option maxHeartbeats 4000000 in
theorem Ek_eq_sum (k : Fin 9) : Ek k = ∑ j' : Fin 9, coefK k j' • Fwv j' := by
  funext i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  exact (certs_valid k i j).symm

set_option maxHeartbeats 4000000 in
/-- The nine standard basis matrices span the whole 3x3 space. -/
theorem span_range_Ek_top : Submodule.span ℚ (Set.range Ek) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro M
  have hM : M = ∑ i : Fin 3, ∑ j : Fin 3, M i j • Ek (fin3 i j) := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat,
      Ek_apply]
    fin_cases a <;> fin_cases b <;> simp [fin3, Fin.val_mk] <;> norm_num [Ek]
  rw [hM]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.2 ⟨fin3 i j, rfl⟩))

/-- Each standard basis matrix lies in the span of the nine instance functionals. -/
theorem Ek_mem_span_Fwv (k : Fin 9) :
    Ek k ∈ Submodule.span ℚ (Set.range Fwv : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [Ek_eq_sum k]
  exact Submodule.sum_mem _ fun j' _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.2 ⟨j', rfl⟩))

/-- span-TOP for the nine instance functionals. -/
theorem span_range_Fwv_top : Submodule.span ℚ (Set.range Fwv : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro M
  have hM : M = ∑ i : Fin 3, ∑ j : Fin 3, M i j • Ek (fin3 i j) := by
    funext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat,
      Ek_apply]
    fin_cases a <;> fin_cases b <;> simp [fin3, Fin.val_mk] <;> norm_num [Ek]
  rw [hM]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Ek_mem_span_Fwv (fin3 i j))

set_option maxHeartbeats 4000000 in
theorem word9_mem_rejects10 (k : Fin 9) :
    c2F AmatS0 BmatS0 xS0 yS0 (word9 k) ∈ rejects10 AmatS0 BmatS0 xS0 yS0 := by
  unfold rejects10 rejects9
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases k
  all_goals
    simp only [word9, Fin.reduceFinMk, Matrix.head_cons, Matrix.tail_cons]
    first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))

theorem Fwv_mem_span_rejects10 (k : Fin 9) :
    Fwv k ∈ Submodule.span ℚ (↑(rejects10 AmatS0 BmatS0 xS0 yS0) :
        Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [← word9_bind k]
  exact Submodule.subset_span (word9_mem_rejects10 k)

theorem rejects10_span_top_S0 :
    Submodule.span ℚ (↑(rejects10 AmatS0 BmatS0 xS0 yS0) :
      Set (Fin 3 → Fin 3 → ℚ)) = ⊤ := by
  have hle : Submodule.span ℚ (Set.range Fwv : Set (Fin 3 → Fin 3 → ℚ))
      ≤ Submodule.span ℚ (↑(rejects10 AmatS0 BmatS0 xS0 yS0) :
        Set (Fin 3 → Fin 3 → ℚ)) := by
    rw [Submodule.span_le]
    intro z hz
    obtain ⟨k, _, rfl⟩ := hz
    exact Fwv_mem_span_rejects10 k
  rw [span_range_Fwv_top] at hle
  exact le_antisymm le_top hle

/-- Generic-branch closure at the class-ii probe seed0 instance: the score
    bridge H (colour 2) with the rejects10 span-TOP is contradictory. -/
theorem generic_branch_class2_S0
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm AmatS0 xS0 w i)
        * (∑ j, Q 2 k j * runm BmatS0 yS0 w.reverse j)) ≠ 0 ↔ Acc w 2) : False := by
  have huA : AmatS0 (none, true) = AmatS0 (none, false) + OG.I1.outerM uS0 vS0 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [AmatS0, ANFS0, uS0, vS0, OG.I1.outerM] <;> norm_num
  have huB : BmatS0 (none, true) = BmatS0 (none, false) + OG.I1.outerM upS0 vpS0 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [BmatS0, BNFS0, upS0, vpS0, OG.I1.outerM] <;> norm_num
  have hxi0 : ∑ i, vS0 i * xS0 i ≠ 0 := by
    simp [Fin.sum_univ_three, vS0, xS0]
  have hnu0 : ∑ i, vpS0 i * yS0 i ≠ 0 := by
    simp [Fin.sum_univ_three, vpS0, yS0]; norm_num
  exact generic_branch_of_span_top AmatS0 BmatS0 xS0 yS0 P Q H uS0 vS0 upS0 vpS0
    huA huB hxi0 hnu0 (rejects10 AmatS0 BmatS0 xS0 yS0)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := rejects10_hsub AmatS0 BmatS0 xS0 yS0 r hr
      exact ⟨w, hw, heq⟩)
    (rejects10_span_top_S0)

end OG.Abside.InstanceS0

#print axioms OG.Abside.InstanceS0.generic_branch_class2_S0
