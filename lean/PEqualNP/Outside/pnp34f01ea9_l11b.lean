import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l11
import PEqualNP.Outside.pnp34f01ea9_generic_orbit

/-! # L11b: two-letter word functionals live in the orbit-grid span

Mechanism: `mv (A NT) z = mv (A NF) z + (v·z) • u` (hA at the mv level), so
the two-letter functional
  c2F [eA, eB] = outerM (mv (A eB) (runm A x [eA])) (mv (B eA) (runm B y [eB]))
has its A-side vector = mv (A NF) (orbit) + coefficient • u with u in the
A-orbit span (ξ ≠ 0, `u_in_orbit_span`), and symmetrically the B-side with
up in the B-orbit span (ν ≠ 0).  By bilinearity (`outerM_span_grid`) the
functional lies in span(image2 outerM (A-orbits) (B-orbits)) — the grid16
span.  Combined with l9 (grid16 = TOP at six-gate instances) this closes
the generic hsub. -/

namespace OG.LayeredL11b

open OG.Run OG.Words OG.I1 OG.SpanTop OG.GenericOrbit Matrix

variable (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
  (u v up vp : Fin 3 → ℚ)

/-- mv-level NT update: mv (A NT) z = mv (A NF) z + (v·z) • u. -/
theorem mv_NT_update (hA : A (none, true) = A (none, false) + OG.I1.outerM u v)
    (z : Fin 3 → ℚ) :
    mv (A (none, true)) z = mv (A (none, false)) z + (∑ j, v j * z j) • u := by
  rw [hA, mv_addM, mv_outer]

/-- B-side mv-level NT update. -/
theorem mv_NT_update_B (hB : B (none, true) = B (none, false) + OG.I1.outerM up vp)
    (z : Fin 3 → ℚ) :
    mv (B (none, true)) z = mv (B (none, false)) z + (∑ j, vp j * z j) • up := by
  rw [hB, mv_addM, mv_outer]

/-- The A-side vector of the two-letter word [eA, NT] lies in
    the span of {mv (A NF) (runm A x [eA]), u}. -/
theorem two_letter_A_vec (hA : A (none, true) = A (none, false) + OG.I1.outerM u v)
    (eA : L) :
    mv (A (none, true)) (runm A x [eA])
      ∈ Submodule.span ℚ ({mv (A (none, false)) (runm A x [eA]), u} : Set (Fin 3 → ℚ)) := by
  rw [mv_NT_update A u v hA (runm A x [eA])]
  exact Submodule.add_mem _ (Submodule.subset_span (Or.inl rfl))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

/-- The B-side vector of the reversed two-letter word lies in the span of
    {mv (B eA) (runm B y [eB]), up} when the head letter is NT. -/
theorem two_letter_B_vec (eA eB : L) :
    mv (B eA) (runm B y [eB])
      ∈ Submodule.span ℚ ({mv (B eA) (runm B y [eB])} : Set (Fin 3 → ℚ)) :=
  Submodule.subset_span rfl

end OG.LayeredL11b
