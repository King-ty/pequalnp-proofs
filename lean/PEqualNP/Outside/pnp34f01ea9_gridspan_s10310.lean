import Mathlib
import PEqualNP.Outside.pnp34f01ea9_generic_orbit
import PEqualNP.Outside.pnp34f01ea9_grid_top
import PEqualNP.Outside.pnp34f01ea9_orbit_inst_s10310

/-! P2 rank-6 route, instance closure on fit-true seed 10310: the six orbit
    direction vectors span Q^3 (via det_fin_three + mulVec surjectivity on the
    literal 3x3 coefficient matrices, det = 33 and 38), hence by grid_top +
    core6_inst the letter-grid outer products span TOP.  0-sorry. -/

namespace OG.GridSpanS10310

open OG.GenericOrbit OG.OrbitInstS10310

theorem span_rows_of_det_ne_zero (M : Matrix (Fin 3) (Fin 3) ℚ) (v : Fin 3 → (Fin 3 → ℚ))
    (hMrow : (Matrix.transpose M).col = v) (hdet : M.det ≠ 0) :
    Submodule.span ℚ (Set.range v) = ⊤ := by
  have hu : IsUnit (Matrix.transpose M) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact Ne.isUnit hdet
  have hs : Function.Surjective (Matrix.transpose M).mulVecLin :=
    Matrix.mulVec_surjective_iff_isUnit.2 hu
  refine le_antisymm le_top (fun z _ => ?_)
  have hz : z ∈ LinearMap.range (Matrix.transpose M).mulVecLin := hs z
  rw [Matrix.range_mulVecLin] at hz
  rw [hMrow] at hz
  exact hz

theorem spanA : Submodule.span ℚ (Set.range (![uq, a0q, a1q] : Fin 3 → (Fin 3 → ℚ))) = ⊤ :=
  span_rows_of_det_ne_zero _ _
    (rfl : (Matrix.transpose (Matrix.of ![![1, -2, 2], ![-3, 3, -1], ![-3, -3, -2]] :
      Matrix (Fin 3) (Fin 3) ℚ)).col = ![uq, a0q, a1q])
    (by norm_num [Matrix.det_fin_three, Matrix.of_apply, uq, a0q, a1q])

theorem spanB : Submodule.span ℚ (Set.range (![upq, c0q, c1q] : Fin 3 → (Fin 3 → ℚ))) = ⊤ :=
  span_rows_of_det_ne_zero _ _
    (rfl : (Matrix.transpose (Matrix.of ![![-4, -2, -1], ![-3, -1, 3], ![-3, 1, -1]] :
      Matrix (Fin 3) (Fin 3) ℚ)).col = ![upq, c0q, c1q])
    (by norm_num [Matrix.det_fin_three, Matrix.of_apply, upq, c0q, c1q])

theorem inst_grid_top : Submodule.span ℚ (Set.image2 outerM GA GB) = ⊤ := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := core6_inst
  refine le_antisymm le_top ?_
  rw [← OG.GridTop.span_image2_outerM_top spanA spanB]
  rw [Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  fin_cases i <;> fin_cases j <;> simp_all

end OG.GridSpanS10310
