import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l26

/-! # L30: six-gate ⇒ orbit-grid TOP interface (l9 re-export)

Direct re-export of the l9 engine (orbit_grid_top, itself built on the
det_Mtrip_eq / li_of_gates / det_ref_linear chain): the orbit-grid theorem
is ALREADY stated in generic-shape form (A2T u v ANF x etc. are the
definitional orbits of the AmatG letter maps), so no transport is needed.
This brick fixes the interface as the grid-TOP half of the generic h2
attack (the rejects-span half lives in l5a/l5b/l18).  0-sorry. -/

namespace OG.LayeredL30

open OG.Run OG.Words OG.I1 OG.SpanTop OG.GenericOrbit OG.LayeredL12 OG.LayeredL6
  OG.LayeredL8 OG.LayeredL9

variable (ANF BNF : Fin 3 → Fin 3 → ℚ)
  (u v a0 b0 x : Fin 3 → ℚ) (up vp c0 d0 y : Fin 3 → ℚ)

/-- Grid-TOP at the generic pair: six gates nonzero ⟹ the 3x3 orbit grid
    of the AmatG/BmatG instance spans the full matrix space. -/
theorem orbit_grid_top_G
    (hxi : ∑ j, v j * x j ≠ 0) (hb0x : ∑ j, b0 j * x j ≠ 0)
    (hD : (Mref ANF u a0 x).det ≠ 0)
    (hnu : ∑ j, vp j * y j ≠ 0) (hd0y : ∑ j, d0 j * y j ≠ 0)
    (hE : (MBref BNF up c0 y).det ≠ 0) :
    Submodule.span ℚ (Set.image2 I1.outerM
      ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x} : Set (Fin 3 → ℚ))
      ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y} : Set (Fin 3 → ℚ))) = ⊤ :=
  orbit_grid_top ANF BNF u v a0 b0 x up vp c0 d0 y hxi hb0x hD hnu hd0y hE

end OG.LayeredL30
