import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l5b
import PEqualNP.Outside.pnp34f01ea9_class2_states
import PEqualNP.Outside.pnp34f01ea9_class2_rescue

/-! # Class-ii layered assembly, leg 1: fixed-prefix group sweep

Goal: weaken `layered_chain_top`'s `hA : span (range GA) = ⊤` to the class-ii
shape (A side only 2-dim).  First leg: with the B family spanning TOP, the
group rows of a fixed prefix (left factor fixed at `a`) span every rank-1
matrix with that same left factor.  Generic tensor core, 0-sorry.
-/

namespace OG.Abside

open OG.I1

/-- **class2_subset_sweep**: with the B family spanning TOP, the group rows
of a fixed prefix (left factor fixed at `a`) span every rank-1 matrix with
that same left factor.  Route: fix j₀ with GB j₀ ≠ 0 (exists since span TOP
with 4 vectors, at least one nonzero); for each standard unit e_j, write
v = GB j₀ * (v·w) + w' where w' ⊥ ... — cleaner: the map v ↦ outerM a v is
linear; GB spanning ⊤ means v ∈ span(GB); linearity carries span through. -/
theorem class2_subset_sweep
    {GB : Fin 4 → (Fin 3 → ℚ)} (a : Fin 3 → ℚ)
    (hB : Submodule.span ℚ (Set.range GB) = ⊤) :
    ∀ v : Fin 3 → ℚ, outerM a v ∈
      Submodule.span ℚ (Set.range fun j => outerM a (GB j)) := by
  intro v
  -- span(GB) = ⊤ means v ∈ span(GB); the map L : v ↦ outerM a v is linear;
  -- apply span-le via map.
  have hv : v ∈ Submodule.span ℚ (Set.range GB) := by rw [hB]; exact Submodule.mem_top
  -- L = (outerM a ·) as a linear map
  let L : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → Fin 3 → ℚ) :=
    { toFun := fun w => outerM a w
      map_add' := by
        intro u w
        funext i j
        simp only [outerM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := by
        intro c w
        funext i j
        simp only [outerM, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hmem : L v ∈ Submodule.map L (Submodule.span ℚ (Set.range GB)) :=
    Submodule.mem_map_of_mem hv
  have hmapspan : Submodule.map L (Submodule.span ℚ (Set.range GB))
      = Submodule.span ℚ (L '' (Set.range GB)) := by
    rw [Submodule.map_span]
  rw [hmapspan] at hmem
  -- L '' range GB = range (fun j => outerM a (GB j))
  have himg : L '' (Set.range GB) = Set.range fun j => outerM a (GB j) := by
    ext M
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨j, hj, hM⟩
      obtain ⟨i, hi⟩ := hj
      refine ⟨i, ?_⟩
      rw [← hM, hi]
      rfl
    · rintro ⟨j, hj⟩
      exact ⟨GB j, ⟨j, rfl⟩, hj⟩
  rw [himg] at hmem
  exact hmem

end OG.Abside
