import Mathlib
import PEqualNP.Outside.pnp34f01ea9_class2_chain

/-! # Class-ii 9-cover engine: nine LI group rows force the reject span TOP

The class-ii chain so far (all 0-sorry): B span TOP sweeps every fixed-prefix
group to a full rank-3 slice block (subset_sweep + slice legs), and a group
triple {outer a b0, outer a (b0+μ•g), outer a w} is LI whenever the B-side
triple is (chain_group_rank3).  The final assembly step is inherently
instance-level: exhibit nine reject words whose rows form a linearly
independent family.  This file lands the generic engine that consumes such
data:

  class2_nine_li_span_top : nine LI vectors in the 9-dim matrix space span TOP.

  class2_cover_top : nine LI group rows, each a reject word, force
    span(rejects) = TOP — exactly the `hfull` consumed by
    OG.Unified.generic_branch_unified.

The instance gate (which nine words, numerically verified LI at s10310 and
at the class-ii probe seeds) is the next brick, alongside the probe
`dl/_h2_class2_state_rescue.py` (25/25 seeds, grid rank 9).  0-sorry.
-/

namespace OG.Abside

/-- Nine linearly independent vectors in the 9-dimensional matrix space
    `Fin 3 → Fin 3 → ℚ` span TOP. -/
theorem class2_nine_li_span_top {v : Fin 9 → (Fin 3 → Fin 3 → ℚ)}
    (hli : LinearIndependent ℚ v) :
    Submodule.span ℚ (Set.range v) = ⊤ := by
  have hcard : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = 9 := by
    rw [finrank_span_eq_card hli]
    simp
  have h2 : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by simp
  have htop : Module.finrank ℚ (Fin 3 → Fin 3 → ℚ) = 9 := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card]
  exact Submodule.eq_top_of_finrank_eq (by rw [hcard, htop])

/-- **class2_cover_top** (9-cover engine): nine linearly independent group
    rows, each lying in the reject set, force the reject span to be TOP.
    This is the class-ii replacement of `layered_chain_top`'s grid-TOP step:
    instead of A×B both spanning ⊤, the fixed-prefix groups carry nine LI
    rows directly from the reject pool. -/
theorem class2_cover_top (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (v9 : Fin 9 → (Fin 3 → Fin 3 → ℚ))
    (hv9 : ∀ k, v9 k ∈ (rejects : Set (Fin 3 → Fin 3 → ℚ)))
    (hli : LinearIndependent ℚ v9) :
    Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ := by
  have hsub : Submodule.span ℚ (Set.range v9)
      ≤ Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) := by
    rw [Submodule.span_le]
    intro z hz
    obtain ⟨k, _, rfl⟩ := hz
    exact Submodule.subset_span (hv9 k)
  have htop := class2_nine_li_span_top hli
  rw [htop] at hsub
  exact le_antisymm le_top hsub

end OG.Abside

#print axioms OG.Abside.class2_nine_li_span_top
#print axioms OG.Abside.class2_cover_top
