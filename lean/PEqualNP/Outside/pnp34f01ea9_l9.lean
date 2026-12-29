import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l6
import PEqualNP.Outside.pnp34f01ea9_l7
import PEqualNP.Outside.pnp34f01ea9_l8
import PEqualNP.Outside.pnp34f01ea9_l4_span3
import PEqualNP.Outside.pnp34f01ea9_grid_top

/-! # L9: generic orbit spans are TOP at any fit instance (six scalar gates)

Assembly: l6's `li_of_gates` (A-side) and l8's `liB_of_gates` (B-side)
reduce the two orbit-triple LI conditions to six single scalars
{xi, b0x, D-lin} × {nu, d0y, E-lin}.  With them nonzero, the triples are
LI; `span_top_of_li3` (3-dim ambient) makes each triple span TOP; and
`span_image2_outerM_top` lifts the pair to the outerM grid spanning the
full 3x3 matrix space.  This is the generic engine the layered span-TOP
attack consumes: **any fit instance whose six gates are nonzero has
span(orbit-grid) = TOP**. -/

namespace OG.LayeredL9

open OG.GenericOrbit OG.LayeredL6 OG.LayeredL8 OG.LayeredL4B OG.GridTop Matrix

variable (ANF BNF : Fin 3 → Fin 3 → ℚ)
  (u v a0 b0 x : Fin 3 → ℚ) (up vp c0 d0 y : Fin 3 → ℚ)

/-- A-side orbit triple spans TOP (six-gate form, A half). -/
theorem spanA_top (hxi : ∑ j, v j * x j ≠ 0) (hb0x : ∑ j, b0 j * x j ≠ 0)
    (hD : (Mref ANF u a0 x).det ≠ 0) :
    Submodule.span ℚ ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x} : Set (Fin 3 → ℚ)) = ⊤ :=
  span_top_of_li3 (li_of_gates ANF u v a0 b0 x hxi hb0x hD)

/-- B-side orbit triple spans TOP (six-gate form, B half). -/
theorem spanB_top (hnu : ∑ j, vp j * y j ≠ 0) (hd0y : ∑ j, d0 j * y j ≠ 0)
    (hE : (MBref BNF up c0 y).det ≠ 0) :
    Submodule.span ℚ ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y} : Set (Fin 3 → ℚ)) = ⊤ :=
  span_top_of_li3 (liB_of_gates BNF up vp c0 d0 y hnu hd0y hE)

/-- **The six-scalar generic engine.**  Any fit instance with all six gates
    nonzero has its 3x3 outerM orbit-grid spanning the full matrix space. -/
theorem orbit_grid_top (hxi : ∑ j, v j * x j ≠ 0) (hb0x : ∑ j, b0 j * x j ≠ 0)
    (hD : (Mref ANF u a0 x).det ≠ 0)
    (hnu : ∑ j, vp j * y j ≠ 0) (hd0y : ∑ j, d0 j * y j ≠ 0)
    (hE : (MBref BNF up c0 y).det ≠ 0) :
    Submodule.span ℚ (Set.image2 I1.outerM
      ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x} : Set (Fin 3 → ℚ))
      ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y} : Set (Fin 3 → ℚ))) = ⊤ :=
  span_image2_outerM_top
    (spanA_top ANF u v a0 b0 x hxi hb0x hD)
    (spanB_top BNF up vp c0 d0 y hnu hd0y hE)

end OG.LayeredL9
