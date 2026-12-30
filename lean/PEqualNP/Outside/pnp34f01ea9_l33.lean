import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l10
import PEqualNP.Outside.pnp34f01ea9_spantop

/-! # L33: the NT single-word bilinear expansion (h2 deficient-case ingredient)

F_[NT] = outerM(A_NT x)(B_NT y); with A_NT = A_NF + u⊗v and B_NT = B_NF + up⊗vp,
bilinear expansion gives
  F_[NT] = F_[NF] + xi • outer(u, B_NF y) + nu • outer(A_NF x, up)
         + (xi*nu) • outer(u, up)
Four terms: the reject word F_[NF] plus three orbit-direction tensors.
Numeric ground: 60/60 exact (dl/_h2_orbitgrid_in_span.out follow-up).  0-sorry. -/

namespace OG.LayeredL33

open OG.Run OG.Words OG.I1 OG.SpanTop

variable (A B : L → Fin 3 → Fin 3 → ℚ) (x y u v up vp : Fin 3 → ℚ)

/-- Bilinear expansion: mv(A + u⊗v) x = mv A x + (v·x)•u (reused from l11b). -/
theorem mv_NT_expansion (hA : A (none, true) = A (none, false) + OG.I1.outerM u v)
    (z : Fin 3 → ℚ) :
    mv (A (none, true)) z = mv (A (none, false)) z + (∑ j, v j * z j) • u := by
  rw [hA, mv_addM, mv_outer]

/-- The four-term decomposition of F_[NT]. -/
theorem FNT_four_terms
    (hA : A (none, true) = A (none, false) + OG.I1.outerM u v)
    (hB : B (none, true) = B (none, false) + OG.I1.outerM up vp) :
    OG.I1.outerM (mv (A (none, true)) x) (mv (B (none, true)) y)
      = OG.I1.outerM (mv (A (none, false)) x) (mv (B (none, false)) y)
      + (∑ j, v j * x j) • OG.I1.outerM u (mv (B (none, false)) y)
      + (∑ j, vp j * y j) • OG.I1.outerM (mv (A (none, false)) x) up
      + ((∑ j, v j * x j) * (∑ j, vp j * y j)) • OG.I1.outerM u up := by
  rw [mv_NT_expansion A u v hA x, mv_NT_expansion B up vp hB y]
  have h := OG.SpanTop.outer_pair_diff (mv (A (none, false)) x)
    (mv (B (none, false)) y) u up (∑ j, v j * x j) (∑ j, vp j * y j)
  linear_combination h

end OG.LayeredL33
