import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l14
import PEqualNP.Outside.pnp34f01ea9_l17

/-! # L18: generic rejects11 span bridges

Packages the carrier-subset span bridges between the 9-word and 11-word
carrier sets (rejects9 + [NT,1F] + [NT,0F]): span monotonicity 9⊆11 and
the 9→11 span-TOP lift (smaller TOP ⇒ larger TOP; the 11→9 direction is
false on the residual ~1/300 degenerate instances and must NOT be
re-added).  Per-word generic memberships live in l15-l17.  0-sorry. -/

namespace OG.LayeredL18

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL12 OG.LayeredL15 OG.LayeredL16
  OG.LayeredL17

variable (ANF BNF : Fin 3 → Fin 3 → ℚ)
  (u v a0 b0 a1 b1 x : Fin 3 → ℚ) (up vp c0 d0 c1 d1 y : Fin 3 → ℚ)

/-- rejects9 ⊆ rejects11 as carrier sets (l14, restated for the generic pair). -/
theorem rejects9_le_rejects11 :
    ∀ r ∈ rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y,
      r ∈ rejects11 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y :=
  rejects9_subset_rejects11 _ _ _ _

/-- span(rejects9) ≤ span(rejects11) (generic). -/
theorem span_rejects9_le_rejects11 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANF u v a0 b0 a1 b1)
        (BmatG BNF up vp c0 d0 c1 d1) x y) : Set (Fin 3 → Fin 3 → ℚ))
      ≤ Submodule.span ℚ (↑(rejects11 (AmatG ANF u v a0 b0 a1 b1)
        (BmatG BNF up vp c0 d0 c1 d1) x y) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [Submodule.span_le]
  exact Set.Subset.trans (fun z hz => Finset.mem_coe.mpr
    (rejects9_subset_rejects11 _ _ _ _ (Finset.mem_coe.mp hz)))
    (fun z hz => Submodule.subset_span hz)

/-- span-TOP for rejects9 lifts to rejects11 (generic) — the correct direction:
    the 11-word carrier set spans TOP as soon as the 9-word family does; the
    per-instance det certificate over the 11-word family additionally covers
    the ~1/300 residual instances where rejects9 alone degenerates. -/
theorem rejects11_span_top_of_rejects9
    (h9 : Submodule.span ℚ (↑(rejects9 (AmatG ANF u v a0 b0 a1 b1)
        (BmatG BNF up vp c0 d0 c1 d1) x y) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤) :
    Submodule.span ℚ (↑(rejects11 (AmatG ANF u v a0 b0 a1 b1)
        (BmatG BNF up vp c0 d0 c1 d1) x y) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  span_top_of_span_subset (rejects9_subset_rejects11 _ _ _ _) h9

end OG.LayeredL18
