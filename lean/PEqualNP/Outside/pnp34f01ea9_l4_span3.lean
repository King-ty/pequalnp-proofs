import Mathlib
import PEqualNP.Outside.pnp34f01ea9_layered_L3
import PEqualNP.Outside.pnp34f01ea9_grid_top

/-! L4 brick B: linear-independence criterion for the grid9 hypotheses.

    `OG.GenericOrbit.outerM_grid9_top` consumes
    `hspanA : forall x, x in span {u, a0, a1}` (and hspanB).  This brick
    packages the standard criterion: three linearly independent vectors in
    `Fin 3 -> Q` span the whole space, via
    `Submodule.eq_top_of_finrank_eq` with finrank lifted through
    `LinearIndependent` span-degree bounds.  0-sorry. -/

namespace OG.LayeredL4B

open OG.Run OG.Words OG.I1 OG.SpanTop OG.GridTop

/-- Three linearly independent vectors in `Fin 3 → ℚ` span the whole space. -/
theorem span_top_of_li3 {u a0 a1 : Fin 3 → ℚ}
    (hli : LinearIndependent ℚ ![u, a0, a1]) :
    Submodule.span ℚ ({u, a0, a1} : Set (Fin 3 → ℚ)) = ⊤ := by
  have hrange : Set.range (![u, a0, a1] : Fin 3 → (Fin 3 → ℚ))
      = ({u, a0, a1} : Set (Fin 3 → ℚ)) := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      fin_cases p <;> simp
    · intro hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hdim : Module.finrank ℚ
      (Submodule.span ℚ ({u, a0, a1} : Set (Fin 3 → ℚ))) = 3 := by
    have h1 : Module.finrank ℚ
        (Submodule.span ℚ (Set.range (![u, a0, a1] : Fin 3 → (Fin 3 → ℚ)))) = 3 :=
      finrank_span_eq_card hli
    rwa [hrange] at h1
  have hamb : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by
    simpa using Module.finrank_pi (ℚ) (ι := Fin 3)
  exact Submodule.eq_top_of_finrank_eq (by rw [hdim, hamb])

end OG.LayeredL4B
