import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l12
import PEqualNP.Outside.pnp34f01ea9_generic_orbit

/-! # L13: two-letter word functionals live in the grid span (generic)

First concrete case, the shape-setter: `c2F [NF, 2T]`.
A-side: `mv (A 2T) (A2F x)` — by `AmatG` unfolding (2T = ANF + u⊗v) and
`mv_outer`, equals `A2F ANF x + (v·A2F x) • u` where u ∈ GridA span (six-gate);
B-side: the reversed word is [2T, NF], giving `mv (B NF) (B 2T y) = BNF y = B0F`
(2T has no B update).  By `outer_pair_diff` the functional is
  c2F [NF] + (v·A2F x) • outerM u (B0F y)
— the NF grid tensor plus an orbit-direction term.  Since (at six-gate
instances) both the grid span is TOP, membership in the grid span is
immediate; the structural content is the decomposition itself. -/

namespace OG.LayeredL13

open OG.Run OG.Words OG.I1 OG.SpanTop OG.GenericOrbit OG.LayeredL12 Matrix

variable (ANF BNF : Fin 3 → Fin 3 → ℚ)
  (u v a0 b0 a1 b1 x : Fin 3 → ℚ) (up vp c0 d0 c1 d1 y : Fin 3 → ℚ)

/-- mv (A 2T) z = mv (A 2F) z + (v·z) • u  (AmatG: A 2T = A 2F + u⊗v). -/
theorem mv_2T_update (z : Fin 3 → ℚ) :
    mv (AmatG ANF u v a0 b0 a1 b1 (some 2, true)) z
      = mv (AmatG ANF u v a0 b0 a1 b1 (some 2, false)) z + (∑ j, v j * z j) • u := by
  show mv (ANF + OG.I1.outerM u v) z = mv ANF z + (∑ j, v j * z j) • u
  rw [mv_addM, mv_outer]

/-- B-side of [NF,2T]: B 2T = BNF + c0⊗d0 + c1⊗d1 + up⊗vp (BmatG! all three
    rank-one updates), so mv BNF (B 2T y) = BNF(BNF y) + (d0·y)•BNF c0
    + (d1·y)•BNF c1 + (vp·y)•BNF up — the c0/c1 terms are the grid-carrying
    part (core6 transport consumes them). -/
theorem mv_B_2T_head :
    mv (BmatG BNF up vp c0 d0 c1 d1 (none, false))
      (mv (BmatG BNF up vp c0 d0 c1 d1 (some 2, true)) y)
      = mv (BmatG BNF up vp c0 d0 c1 d1 (none, false))
          (mv (BmatG BNF up vp c0 d0 c1 d1 (none, false)) y)
        + (∑ j, d0 j * y j) • mv BNF c0
        + (∑ j, d1 j * y j) • mv BNF c1
        + (∑ j, vp j * y j) • mv BNF up := by
  simp only [BmatG]
  funext i1
  simp only [mv, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    OG.I1.outerM, mv_outer, mv_addM]
  ring

end OG.LayeredL13
