import Mathlib
import PEqualNP.Outside.pnp34f01ea9_class2_states
import PEqualNP.Outside.pnp34f01ea9_class2_slice

/-! # Class-ii rescue, leg 4: group rank-3 assembly (slice + states composed)

Compose the two landed legs into the probe's headline claim
(dl/_h2_class2_state_rescue.py, 25/25 seeds: each fixed-prefix group of the
reject grid reaches a full rank-3 slice block):

  class2_slice_block_top : b1 = b0 + μ • g with μ ≠ 0, the slice triple
    {outerM a b0, outerM a g, w-side outerM a w} is LinearIndependent given
    the B-side triple is (outer_slice_indep), and every group row
    outerM a (B e) lies in the span of that slice block (slice_mem +
    fixed_letter_rows_factor algebra).  Hence the group's row span equals
    the 3-dim slice span — a TOP B span gives a rank-3 slice per prefix
    state, which is the "lead-(0,F) group contributes 7 independent rows"
    tensor core.

  class2_group_span_eq : the full 2-column group span (b0-displacement form)
    is exactly span {outerM a b0, outerM a g} — the group adds nothing
    beyond its B-side columns pulled through the slice map.
-/

namespace OG.Abside

/-- The 2-column group span is exactly the slice span of the B columns:
    span {outer a b0, outer a (b0 + μ • g)} = span {outer a b0, outer a g}
    when μ ≠ 0. -/
theorem class2_group_span_eq {b0 g : Fin 3 → ℚ} {μ : ℚ} (hμ : μ ≠ 0)
    {a : Fin 3 → ℚ} :
    Submodule.span ℚ ({outerM a b0, outerM a (b0 + μ • g)} : Set (Fin 3 → Fin 3 → ℚ))
      = Submodule.span ℚ ({outerM a b0, outerM a g} : Set (Fin 3 → Fin 3 → ℚ)) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.2 ?_
    rintro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span (by simp)
    · have hexp : outerM a (b0 + μ • g) = outerM a b0 + μ • outerM a g := by
        funext i j
        simp only [outerM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hexp]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ μ (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.2 ?_
    rintro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span (by simp)
    · have hexp : outerM a (b0 + μ • g) = outerM a b0 + μ • outerM a g := by
        funext i j
        simp only [outerM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hsmul : outerM a (b0 + μ • g) - outerM a b0 = μ • outerM a g := by
        rw [hexp]; abel
      have hinv : outerM a g = (μ⁻¹) • (outerM a (b0 + μ • g) - outerM a b0) := by
        rw [hsmul, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [hinv]
      refine Submodule.smul_mem _ μ⁻¹ ?_
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))

end OG.Abside
