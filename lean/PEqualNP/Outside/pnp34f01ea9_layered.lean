import Mathlib
import PEqualNP.Outside.pnp34f01ea9_generic_orbit
import PEqualNP.Outside.pnp34f01ea9_grid_top

/-! Layered assembly lemmas (design doc `dl/_generic_route_DESIGN.md` L1+L2).

    L1 `span_top_of_layered`: if the A-side factor set spans the whole space,
    the B-side factor set spans the whole space, and every pure tensor
    `outerM g h` of generators lies in `span S`, then `span S = ⊤`.
    Assembly only: `OG.GridTop.span_image2_outerM_top` + `Submodule.span_le`.

    L2 `outerM_mem_span_of_layered`: tensor transport — if every pure tensor of
    generators lies in `span S`, then `outerM a b ∈ span S` for all
    `a ∈ span gs`, `b ∈ span hs`.  One line via `OG.GenericOrbit.outerM_span_grid`
    (bilinearity of `outerM` already packaged there).  0-sorry. -/

namespace OG.Layered

open OG.GenericOrbit

/-- The key `span_le` step shared by L1 and L2: the pure-tensor grid over the
    generators of `gs`/`hs` already lands in `span ↑S`. -/
private theorem image2_le_of_gen {S : Finset (Fin 3 → Fin 3 → ℚ)}
    {gs hs : Finset (Fin 3 → ℚ)}
    (hgen : ∀ g ∈ gs, ∀ h ∈ hs, outerM g h ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ))) :
    Submodule.span ℚ (Set.image2 outerM (↑gs : Set (Fin 3 → ℚ)) (↑hs : Set (Fin 3 → ℚ))) ≤
      Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [Submodule.span_le]
  rintro x ⟨g, hg, h, hh, rfl⟩
  exact hgen g (Finset.mem_coe.mpr hg) h (Finset.mem_coe.mpr hh)

/-- **L1 (assembly).** If both factor sets span the whole spaces and every
    generator pure tensor lies in `span ↑S`, then `span ↑S = ⊤`. -/
theorem span_top_of_layered
    (S : Finset (Fin 3 → Fin 3 → ℚ)) (gs hs : Finset (Fin 3 → ℚ))
    (hA : Submodule.span ℚ (↑gs : Set (Fin 3 → ℚ)) = ⊤)
    (hB : Submodule.span ℚ (↑hs : Set (Fin 3 → ℚ)) = ⊤)
    (hgen : ∀ g ∈ gs, ∀ h ∈ hs, outerM g h ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ))) :
    Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  le_antisymm le_top
    (by rw [← OG.GridTop.span_image2_outerM_top hA hB]
        exact image2_le_of_gen hgen)

/-- **L2 (tensor transport).** If every generator pure tensor lies in
    `span ↑S`, then `outerM a b ∈ span ↑S` for all `a ∈ span gs`,
    `b ∈ span hs`. -/
theorem outerM_mem_span_of_layered
    (S : Finset (Fin 3 → Fin 3 → ℚ)) (gs hs : Finset (Fin 3 → ℚ))
    (hgen : ∀ g ∈ gs, ∀ h' ∈ hs, outerM g h' ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    {a b : Fin 3 → ℚ}
    (ha : a ∈ Submodule.span ℚ (↑gs : Set (Fin 3 → ℚ)))
    (hb : b ∈ Submodule.span ℚ (↑hs : Set (Fin 3 → ℚ))) :
    outerM a b ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) :=
  image2_le_of_gen hgen (OG.GenericOrbit.outerM_span_grid ha hb)

end OG.Layered
