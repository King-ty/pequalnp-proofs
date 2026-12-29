import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l11b
import PEqualNP.Outside.pnp34f01ea9_generic_orbit

/-! # L12: single-letter word functionals are orbit-grid tensors (generic)

The three single-letter reject words [NF], [0F], [1F] have functionals that
are orbit-grid tensors by definition unfolding:
  c2F [NF]  = outerM (A2F ANF x) (B0F BNF y)   — grid(0,0)
  c2F [0F]  = outerM (A0F ...) (B0F BNF y)     — grid(3,0)  (B side unchanged)
  c2F [1F]  = outerM (A1F ...) (B1F c0 d0 BNF y) — grid(2,2)
because a single-letter word reverses to itself and runm A x [e] = mv (A e) x.
These are the diagonal/corner entries of the l9 grid; at six-gate instances
the grid span is TOP, so the single-letter functionals are automatic. -/

namespace OG.LayeredL12

open OG.Run OG.Words OG.I1 OG.SpanTop OG.GenericOrbit Matrix

variable (ANF BNF : Fin 3 → Fin 3 → ℚ)
  (u v a0 b0 a1 b1 x : Fin 3 → ℚ) (up vp c0 d0 c1 d1 y : Fin 3 → ℚ)

/-- Generic fit-instance A-matrix (h0 = h1 = 0 specialization matching the
    generic_orbit defs: A2T = A NT, A1F = A 1F, A0F = A 0F). -/
def AmatG : L → Fin 3 → Fin 3 → ℚ := fun e => match e with
  | (Option.none, false) => ANF
  | (Option.none, true) => fun i j => ANF i j + u i * v j
  | (Option.some 2, false) => ANF
  | (Option.some 2, true) => fun i j => ANF i j + u i * v j
  | (Option.some 1, false) => fun i j => ANF i j + a0 i * b0 j
  | (Option.some 1, true) => fun i j => ANF i j + a0 i * b0 j + u i * v j
  | (Option.some 0, false) => fun i j => ANF i j + a0 i * b0 j + a1 i * b1 j
  | (Option.some 0, true) => fun i j => ANF i j + a0 i * b0 j + a1 i * b1 j + u i * v j

/-- Generic fit-instance B-matrix (g0 = g1 = 0 specialization: B0T = B NT,
    B1F = B 1F, B2F = B 2F). -/
def BmatG : L → Fin 3 → Fin 3 → ℚ := fun e => match e with
  | (Option.none, false) => BNF
  | (Option.none, true) => fun i j => BNF i j + up i * vp j
  | (Option.some 0, false) => BNF
  | (Option.some 0, true) => fun i j => BNF i j + up i * vp j
  | (Option.some 1, false) => fun i j => BNF i j + c0 i * d0 j
  | (Option.some 1, true) => fun i j => BNF i j + c0 i * d0 j + up i * vp j
  | (Option.some 2, false) => fun i j => BNF i j + c0 i * d0 j + c1 i * d1 j
  | (Option.some 2, true) => fun i j => BNF i j + c0 i * d0 j + c1 i * d1 j + up i * vp j

/-- Grid orbit sets (generic). -/
def GridA : Set (Fin 3 → ℚ) :=
  {A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x}

def GridB : Set (Fin 3 → ℚ) :=
  {B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y}

/-- c2F [NF] = grid(0,0). -/
theorem c2F_NF_grid :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false)]
      = OG.I1.outerM (A2F ANF x) (B0F BNF y) := rfl

/-- c2F [0F] = grid(3,0). -/
theorem c2F_0F_grid :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 0, false)]
      = OG.I1.outerM (A0F a0 a1 b0 b1 ANF x) (B0F BNF y) := by
  simp only [c2F, runm_single, AmatG, BmatG, List.reverse_cons, List.reverse_nil,
    List.nil_append, Option.some.injEq]
  funext i1 j1
  fin_cases i1 <;> fin_cases j1 <;>
    simp only [A0F, A1F, B0F, A2F, mv, OG.I1.outerM, Fin.sum_univ_three] <;>
    ring

/-- c2F [1F] = grid(2,2). -/
theorem c2F_1F_grid :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 1, false)]
      = OG.I1.outerM (A1F a0 b0 ANF x) (B1F c0 d0 BNF y) := by
  simp only [c2F, runm_single, AmatG, BmatG, List.reverse_cons, List.reverse_nil,
    List.nil_append, Option.some.injEq]
  funext i1 j1
  fin_cases i1 <;> fin_cases j1 <;>
    simp only [A1F, B1F, A2F, B0F, mv, OG.I1.outerM, Fin.sum_univ_three] <;>
    ring

end OG.LayeredL12
